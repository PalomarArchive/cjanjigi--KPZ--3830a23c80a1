module

public import GreensCDRP.Chaos.Positivity.PolymerKernelCells
public import GreensCDRP.Frozen.Assumptions.RhoK
import GreensCDRP.Chaos.Positivity.PolymerBridges
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.WalshChaos.RhoKNorm
import GreensCDRP.WalshChaos.RhoKMeasurable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import RandomWalk.Counting
import Mathlib.Tactic

/-! # Gaussian domination on cells without unit gaps

Discrete approximation used for the moment input in `lem:mombd`; the limiting kernel is
the kernel of `eq:SHEchaos`.
-/

@[expose] public section

open MeasureTheory Filter Topology RandomWalk Classical
open scoped BigOperators ENNReal

namespace GreensCDRP.PolymerKernelLimit

/-- The points `(0, 0), q_1, …, q_K, (τ, 0)`. Auxiliary to `lem:mombd`. -/
def paddedCoordinates (K : ℕ) (τ : ℝ) (q : Fin K → ℝ × ℝ) : Fin (K + 2) → ℝ × ℝ :=
  Fin.cons (0, 0) (Fin.snoc q (τ, 0))

/-- The padded continuum coordinates start at the origin; auxiliary to `lem:mombd`. -/
theorem paddedCoordinates_zero (K : ℕ) (τ : ℝ) (q : Fin K → ℝ × ℝ) : paddedCoordinates K τ q 0 = (0, 0) := rfl

/-- Interior padded continuum coordinates are unchanged; auxiliary to `lem:mombd`. -/
theorem paddedCoordinates_inner (K : ℕ) (τ : ℝ) (q : Fin K → ℝ × ℝ) (j : Fin K) :
    paddedCoordinates K τ q j.castSucc.succ = q j := by
  simp [paddedCoordinates]

/-- The padded continuum coordinates end at the terminal point; auxiliary to `lem:mombd`. -/
theorem paddedCoordinates_last' (K : ℕ) (τ : ℝ) (q : Fin K → ℝ × ℝ) :
    paddedCoordinates K τ q (Fin.last K).succ = (τ, 0) := by
  simp [paddedCoordinates]

/-- Position of every point of `q` relative to the discrete points of its cell. Auxiliary to `lem:mombd`. -/
theorem productCell_bounds {n K : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {a : Fin K → ↥(polymerIndices n)} {q : Fin K → ℝ × ℝ} (hq : q ∈ productCell n K τ a)
    (l : Fin (K + 2)) :
    (paddedTimes n K a l : ℝ) * polymerMesh n τ - polymerMesh n τ ≤ (paddedCoordinates K τ q l).1 ∧
      (paddedCoordinates K τ q l).1 ≤ (paddedTimes n K a l : ℝ) * polymerMesh n τ ∧
      |(paddedCoordinates K τ q l).2 - (paddedSites n K a l : ℝ) * Real.sqrt (polymerMesh n τ)| ≤
        Real.sqrt (polymerMesh n τ) := by
  have hε := mesh_pos (n := n) hτ
  have hs := Real.sqrt_pos.2 hε
  cases l using Fin.cases with
  | zero =>
    simp only [paddedTimes_zero, paddedSites_zero, paddedCoordinates_zero, Nat.cast_zero, Int.cast_zero,
      zero_mul, sub_zero, abs_zero]
    exact ⟨by linarith, le_refl _, hs.le⟩
  | succ l =>
    cases l using Fin.lastCases with
    | last =>
      rw [paddedTimes_last', paddedSites_last', paddedCoordinates_last', length_mul_mesh]
      simp only [Int.cast_zero, zero_mul, sub_zero, abs_zero]
      exact ⟨by linarith, le_refl _, hs.le⟩
    | cast j =>
      rw [paddedTimes_inner, paddedSites_inner, paddedCoordinates_inner]
      have h := hq j (Set.mem_univ j)
      simp only [polymerCell, Set.mem_prod, Set.mem_Ico] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      refine ⟨by linarith, h2.le, ?_⟩
      rw [abs_le]
      constructor <;> nlinarith

/-- One gap factor of a good cell is dominated by a heat factor of larger variance. -/
private theorem factor_le {c C : ℝ} (hc : 0 < c)
    (hbound : ∀ (m : ℕ) (z : ℤ), 1 ≤ m →
      walkProbability m z ≤ C * (m : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-c * (z : ℝ) ^ 2 / (m : ℝ)))
    {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) {z : ℤ} {t x : ℝ}
    (ht1 : (m : ℝ) * ε - ε ≤ t) (ht2 : t ≤ (m : ℝ) * ε + ε)
    (hx : |x - (z : ℝ) * Real.sqrt ε| ≤ 2 * Real.sqrt ε) :
    walkProbability m z / (2 * Real.sqrt ε) ≤
      C * Real.sqrt (Real.pi * c / 2) * Real.exp (2 * c) * heat (t * (c / 2)) (x * (c / 2)) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have ht0 : 0 < t := by nlinarith
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hss : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hp := hbound m z (by omega)
  have hC : 0 ≤ C := by
    have h0 : 0 ≤ walkProbability m z := by unfold walkProbability; positivity
    have h1 : 0 < (m : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-c * (z : ℝ) ^ 2 / (m : ℝ)) := by
      positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  rw [Real.rpow_neg (Nat.cast_nonneg m), ← Real.sqrt_eq_rpow] at hp
  unfold heat
  rw [Set.indicator_of_mem (show t * (c / 2) ∈ Set.Ioi (0 : ℝ) by
    simp only [Set.mem_Ioi]; positivity), mul_one]
  -- the exponent
  have hx2 : x ^ 2 ≤ 2 * (z : ℝ) ^ 2 * ε + 8 * ε := by
    have hd : (x - (z : ℝ) * Real.sqrt ε) ^ 2 ≤ 4 * ε := by
      calc (x - (z : ℝ) * Real.sqrt ε) ^ 2 = |x - (z : ℝ) * Real.sqrt ε| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * Real.sqrt ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
        _ = 4 * ε := by rw [mul_pow, hss]; ring
    have h2 : x ^ 2 ≤ 2 * ((z : ℝ) * Real.sqrt ε) ^ 2 +
        2 * (x - (z : ℝ) * Real.sqrt ε) ^ 2 := by
      nlinarith [sq_nonneg ((z : ℝ) * Real.sqrt ε - (x - (z : ℝ) * Real.sqrt ε))]
    rw [mul_pow, hss] at h2
    linarith
  have hkey : x ^ 2 / (4 * t) ≤ 2 + (z : ℝ) ^ 2 / m := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 + (z : ℝ) ^ 2 / m = (2 * m + (z : ℝ) ^ 2) / m := by field_simp
    rw [h1, div_mul_eq_mul_div, le_div_iff₀ hmpos]
    have h2 : 0 ≤ (m - 2) * (8 * m + 2 * (z : ℝ) ^ 2) * ε := by
      apply mul_nonneg (mul_nonneg (by linarith) (by positivity)) hε.le
    nlinarith
  have hexp : Real.exp (-c * (z : ℝ) ^ 2 / m) ≤
      Real.exp (2 * c) * Real.exp (-(x * (c / 2)) ^ 2 / (2 * (t * (c / 2)))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : -(x * (c / 2)) ^ 2 / (2 * (t * (c / 2))) = -(c * (x ^ 2 / (4 * t))) := by
      field_simp
      ring
    rw [h1]
    have h2 : c * (x ^ 2 / (4 * t)) ≤ c * (2 + (z : ℝ) ^ 2 / m) :=
      mul_le_mul_of_nonneg_left hkey hc.le
    have h3 : -c * (z : ℝ) ^ 2 / m = -(c * ((z : ℝ) ^ 2 / m)) := by ring
    rw [h3]
    nlinarith
  -- the prefactor
  have hpre1 : (Real.sqrt m)⁻¹ / (2 * Real.sqrt ε) ≤ (Real.sqrt (2 * t))⁻¹ := by
    have h1 : (Real.sqrt m)⁻¹ / (2 * Real.sqrt ε) = (Real.sqrt (4 * m * ε))⁻¹ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      field_simp
    rw [h1]
    apply inv_anti₀ (Real.sqrt_pos.2 (by positivity))
    apply Real.sqrt_le_sqrt
    nlinarith
  have hpre2 : Real.sqrt (Real.pi * c / 2) * (Real.sqrt (2 * Real.pi * (t * (c / 2))))⁻¹ =
      (Real.sqrt (2 * t))⁻¹ := by
    have h1 : 2 * Real.pi * (t * (c / 2)) = (Real.pi * c / 2) * (2 * t) := by ring
    rw [h1, Real.sqrt_mul (by positivity)]
    have : 0 < Real.sqrt (Real.pi * c / 2) := Real.sqrt_pos.2 (by positivity)
    field_simp
  have hE : 0 ≤ Real.exp (-(x * (c / 2)) ^ 2 / (2 * (t * (c / 2)))) := (Real.exp_pos _).le
  calc walkProbability m z / (2 * Real.sqrt ε)
      ≤ C * (Real.sqrt m)⁻¹ * Real.exp (-c * (z : ℝ) ^ 2 / m) / (2 * Real.sqrt ε) :=
        div_le_div_of_nonneg_right hp (by positivity)
    _ ≤ C * (Real.sqrt m)⁻¹ *
          (Real.exp (2 * c) * Real.exp (-(x * (c / 2)) ^ 2 / (2 * (t * (c / 2))))) /
          (2 * Real.sqrt ε) := by gcongr
    _ = C * Real.exp (2 * c) * Real.exp (-(x * (c / 2)) ^ 2 / (2 * (t * (c / 2)))) *
          ((Real.sqrt m)⁻¹ / (2 * Real.sqrt ε)) := by ring
    _ ≤ C * Real.exp (2 * c) * Real.exp (-(x * (c / 2)) ^ 2 / (2 * (t * (c / 2)))) *
          (Real.sqrt (2 * t))⁻¹ := by gcongr
    _ = C * Real.sqrt (Real.pi * c / 2) * Real.exp (2 * c) *
          ((Real.sqrt (2 * Real.pi * (t * (c / 2))))⁻¹ *
            Real.exp (-(x * (c / 2)) ^ 2 / (2 * (t * (c / 2))))) := by
        rw [← hpre2]; ring

/-- The rescaled endpoints. -/
private theorem paddedCoordinates_smul (K : ℕ) (τ σ : ℝ) (q : Fin K → ℝ × ℝ) :
    (Fin.cons ((0 : ℝ), (0 : ℝ)) (Fin.snoc (σ • q) (τ * σ, (0 : ℝ))) : Fin (K + 2) → ℝ × ℝ) =
      fun l => σ • paddedCoordinates K τ q l := by
  funext l
  cases l using Fin.cases with
  | zero => simp [paddedCoordinates]
  | succ l =>
    cases l using Fin.lastCases with
    | last => simp [paddedCoordinates, mul_comm]
    | cast j => simp [paddedCoordinates]

/-- The rescaled kernel is the product of the rescaled heat factors. -/
private theorem rhoK_smul (K : ℕ) (τ σ : ℝ) (q : Fin K → ℝ × ℝ) :
    rhoK K 0 0 (τ * σ) 0 (σ • q) = ∏ j : Fin (K + 1),
      heat (((paddedCoordinates K τ q j.succ).1 - (paddedCoordinates K τ q j.castSucc).1) * σ)
        (((paddedCoordinates K τ q j.succ).2 - (paddedCoordinates K τ q j.castSucc).2) * σ) := by
  unfold rhoK
  simp only [paddedCoordinates_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  congr 1 <;> ring

/-- The order-`K` kernel at `(0, 0; τ, 0)`, written through the extended points. Auxiliary to `lem:mombd`. -/
theorem rhoK_eq (K : ℕ) (τ : ℝ) (q : Fin K → ℝ × ℝ) :
    rhoK K 0 0 τ 0 q = ∏ j : Fin (K + 1),
      heat ((paddedCoordinates K τ q j.succ).1 - (paddedCoordinates K τ q j.castSucc).1)
        ((paddedCoordinates K τ q j.succ).2 - (paddedCoordinates K τ q j.castSucc).2) := rfl

/-- The Gaussian domination of the kernel on a good cell. -/
private theorem HasNoUnitGap_le {c C : ℝ} (hc : 0 < c)
    (hbound : ∀ (m : ℕ) (z : ℤ), 1 ≤ m →
      walkProbability m z ≤ C * (m : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-c * (z : ℝ) ^ 2 / (m : ℝ)))
    (hlow : ∀ m : ℕ, 2 ≤ m → Even m → c * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ walkProbability m 0)
    {n K : ℕ} {τ : ℝ} (hτ : 0 < τ) {a : Fin K → ↥(polymerIndices n)} (hgood : HasNoUnitGap n K a)
    {q : Fin K → ℝ × ℝ} (hq : q ∈ productCell n K τ a) :
    siteVisitProbability n K a / (2 * Real.sqrt (polymerMesh n τ)) ^ K ≤
      2 * Real.sqrt τ / c * (C * Real.sqrt (Real.pi * c / 2) * Real.exp (2 * c)) ^ (K + 1) *
        rhoK K 0 0 (τ * (c / 2)) 0 ((c / 2) • q) := by
  set ε := polymerMesh n τ with hεdef
  have hε : 0 < ε := mesh_pos hτ
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  set N := polymerLength n with hN
  have hN2 : 2 ≤ N := two_le_length n
  have hD : c * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ walkProbability N 0 :=
    hlow N hN2 (even_polymerLength n)
  have hDpos : 0 < walkProbability N 0 := walkProbability_zero_pos (even_polymerLength n)
  set A := C * Real.sqrt (Real.pi * c / 2) * Real.exp (2 * c) with hA
  -- the gap factors
  have hfac : ∀ j : Fin (K + 1),
      walkProbability (paddedTimes n K a j.succ - paddedTimes n K a j.castSucc)
        (paddedSites n K a j.succ - paddedSites n K a j.castSucc) / (2 * Real.sqrt ε) ≤
      A * heat (((paddedCoordinates K τ q j.succ).1 - (paddedCoordinates K τ q j.castSucc).1) * (c / 2))
        (((paddedCoordinates K τ q j.succ).2 - (paddedCoordinates K τ q j.castSucc).2) * (c / 2)) := by
    intro j
    have hg := hgood j
    have b1 := productCell_bounds hτ hq j.succ
    have b2 := productCell_bounds hτ hq j.castSucc
    have hcast : ((paddedTimes n K a j.succ - paddedTimes n K a j.castSucc : ℕ) : ℝ) =
        (paddedTimes n K a j.succ : ℝ) - paddedTimes n K a j.castSucc := by
      rw [Nat.cast_sub (by omega)]
    apply factor_le hc hbound (by omega) hε
    · rw [hcast]; nlinarith
    · rw [hcast]; nlinarith
    · push_cast
      have h1 := abs_le.1 b1.2.2
      have h2 := abs_le.1 b2.2.2
      rw [abs_le]
      constructor <;> nlinarith
  have hfac0 : ∀ j : Fin (K + 1), 0 ≤
      walkProbability (paddedTimes n K a j.succ - paddedTimes n K a j.castSucc)
        (paddedSites n K a j.succ - paddedSites n K a j.castSucc) / (2 * Real.sqrt ε) := by
    intro j; unfold walkProbability; positivity
  -- the denominator
  have hden : 2 * Real.sqrt ε / walkProbability N 0 ≤ 2 * Real.sqrt τ / c := by
    rw [div_le_div_iff₀ hDpos hc]
    have h1 : Real.sqrt ε * (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt τ := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hε.le, mul_comm, length_mul_mesh]
    have h2 : c * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) = c := by
      rw [mul_assoc, ← Real.rpow_add (by positivity)]
      norm_num
    calc 2 * Real.sqrt ε * c = 2 * Real.sqrt ε * (c * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (N : ℝ) ^ (1 / 2 : ℝ)) := by rw [h2]
      _ = 2 * (Real.sqrt ε * (N : ℝ) ^ (1 / 2 : ℝ)) * (c * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ 2 * (Real.sqrt ε * (N : ℝ) ^ (1 / 2 : ℝ)) * walkProbability N 0 := by gcongr
      _ = 2 * Real.sqrt τ * walkProbability N 0 := by rw [h1]
  -- assemble
  have hsplit : siteVisitProbability n K a / (2 * Real.sqrt ε) ^ K =
      (∏ j : Fin (K + 1), walkProbability (paddedTimes n K a j.succ - paddedTimes n K a j.castSucc)
        (paddedSites n K a j.succ - paddedSites n K a j.castSucc) / (2 * Real.sqrt ε)) *
      (2 * Real.sqrt ε / walkProbability N 0) := by
    unfold siteVisitProbability walkVisitProbability
    simp only []
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change (∏ j : Fin (K + 1), walkProbability (paddedTimes n K a j.succ - paddedTimes n K a j.castSucc)
        (paddedSites n K a j.succ - paddedSites n K a j.castSucc)) / walkProbability N 0 /
          (2 * Real.sqrt ε) ^ K = _
    field_simp
    ring
  rw [hsplit, rhoK_smul]
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => hfac0 j) (fun j _ => hfac j)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  calc _ ≤ (A ^ (K + 1) * ∏ j : Fin (K + 1),
        heat (((paddedCoordinates K τ q j.succ).1 - (paddedCoordinates K τ q j.castSucc).1) * (c / 2))
          (((paddedCoordinates K τ q j.succ).2 - (paddedCoordinates K τ q j.castSucc).2) * (c / 2))) *
        (2 * Real.sqrt τ / c) :=
      mul_le_mul hprod hden (by positivity) (le_trans (Finset.prod_nonneg (fun j _ => hfac0 j))
        hprod)
    _ = _ := by ring

/-- The rescaled continuum kernel is square integrable (`fc_KN-N` and a dilation). -/
private theorem dominatingKernel_memLp {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 < τ) (K : ℕ) :
    MemLp (fun q : Fin K → ℝ × ℝ => rhoK K 0 0 (τ * (c / 2)) 0 ((c / 2) • q)) 2 volume := by
  have hτ' : 0 < τ * (c / 2) := by positivity
  -- Use `fc_KN-N`, then transport square integrability by the nonzero dilation.
  obtain ⟨h1, -⟩ := memLp_and_lintegral_normalized_rhoK_sq K 0 0 (τ * (c / 2)) 0 hτ'
  have hmeas := measurable_rhoK K 0 0 (τ * (c / 2)) 0
  have hh := HeatKernel.heat_pos (show 0 < τ * (c / 2) - 0 by linarith) (0 - 0)
  have h2 : MemLp (fun q : Fin K → ℝ × ℝ => rhoK K 0 0 (τ * (c / 2)) 0 q) 2 volume := by
    have := h1.const_mul (heat (τ * (c / 2) - 0) (0 - 0))
    refine this.congr_norm hmeas.aestronglyMeasurable (Eventually.of_forall (fun q => ?_))
    rw [mul_div_cancel₀ _ hh.ne']
  have h3 := ((memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).1 h2).comp_smul
    (show c / 2 ≠ 0 by positivity)
  exact (memLp_two_iff_integrable_sq
    (hmeas.comp (measurable_const_smul (c / 2))).aestronglyMeasurable).2 h3

/-! #### The square-integrable dominating kernel -/

/-- The dominating function. Auxiliary to `lem:mombd`. -/
noncomputable def dominatingKernel (c C τ : ℝ) (K : ℕ) (q : Fin K → ℝ × ℝ) : ℝ :=
  2 * Real.sqrt τ / c * (C * Real.sqrt (Real.pi * c / 2) * Real.exp (2 * c)) ^ (K + 1) *
    rhoK K 0 0 (τ * (c / 2)) 0 ((c / 2) • q)

/-- The dominating kernel is nonnegative; auxiliary to `lem:mombd`. -/
theorem dominatingKernel_nonneg {c C τ : ℝ} (hc : 0 < c) (hC : 0 < C) (K : ℕ)
    (q : Fin K → ℝ × ℝ) : 0 ≤ dominatingKernel c C τ K q := by
  unfold dominatingKernel
  have : 0 ≤ rhoK K 0 0 (τ * (c / 2)) 0 ((c / 2) • q) :=
    Finset.prod_nonneg (fun j _ => HeatKernel.heat_nonneg _ _)
  positivity

/-- The dominating kernel is square integrable by `fc_KN-N` and dilation; auxiliary to `lem:mombd`. -/
theorem dominatingKernel_memLp' {c C τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (K : ℕ) :
    MemLp (dominatingKernel c C τ K) 2 volume :=
  (dominatingKernel_memLp hc hτ K).const_mul _

/-- The kernel part without unit gaps lies between zero and its dominating kernel; auxiliary to `lem:mombd`. -/
theorem HasNoUnitGap_dominatingKernel {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hbound : ∀ (m : ℕ) (z : ℤ), 1 ≤ m →
      walkProbability m z ≤ C * (m : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-c * (z : ℝ) ^ 2 / (m : ℝ)))
    (hlow : ∀ m : ℕ, 2 ≤ m → Even m → c * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ walkProbability m 0)
    {n K : ℕ} {τ : ℝ} (hτ : 0 < τ) (q : Fin K → ℝ × ℝ) :
    0 ≤ kernelPart n K τ (fun a => IsChronologicalTuple n K a ∧ HasNoUnitGap n K a) q ∧
      kernelPart n K τ (fun a => IsChronologicalTuple n K a ∧ HasNoUnitGap n K a) q ≤ dominatingKernel c C τ K q := by
  have hs := Real.sqrt_pos.2 (mesh_pos (n := n) hτ)
  by_cases h : ∃ a, q ∈ productCell n K τ a
  · obtain ⟨a, ha⟩ := h
    rw [kernelPart_eval hτ _ ha]
    split_ifs with hS
    · exact ⟨div_nonneg (siteVisitProbability_nonneg _ _ _) (by positivity),
        HasNoUnitGap_le hc hbound hlow hτ hS.2 ha⟩
    · exact ⟨le_refl _, dominatingKernel_nonneg hc hC K q⟩
  · simp only [not_exists] at h
    rw [kernelPart_eval_zero _ (fun a _ => h a)]
    exact ⟨le_refl _, dominatingKernel_nonneg hc hC K q⟩

end GreensCDRP.PolymerKernelLimit

end
