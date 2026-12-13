module

public import GreensCDRP.Continuity.KCChainMoment
public import GreensCDRP.Continuity.KCChainIntegral
public import GreensCDRP.Continuity.KCIsoNumeric
public import GreensCDRP.Continuity.KCIsoLinks
public import GreensCDRP.Continuity.KCIsoEdges
import Mathlib.Tactic

/-!
# Isotropic dyadic seminorm moment bound

For `thm:KC(a)` in the regime `ν ≥ m+2+α`, use common dyadic levels, edge and parent-link
moments, and a geometric sum over pair scales. The largest coordinate order controls the
denominator; a separate numerical comparison recovers exactly the constant in `kolm-c-4`.

This describes the corrected parent-chain route. Its reconciliation with E7 is still open;
it is not an assertion that the commented interval-partition proof has been restored.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

/-- Bound the dyadic Hölder seminorm moment by the explicit isotropic constant
(`thm:KC(a)`, `kolm-c-4`) when `ν ≥ m+2+α`. -/
theorem kc_iso_dyadic_bound {m : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1)
    {S Ω : Type*} [MetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S) (hX : ∀ r, Measurable (X r)) {A α ν : ℝ} (hA : 0 ≤ A)
    (hα : 0 < α) (hν' : ((m + 2 : ℕ) : ℝ) + α ≤ ν)
    (hmom : ∀ r s : ↥(kolmogorovChentsovDyadicSet m δ), ∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X r ω) ^ ν) ∂μ ≤
      ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ (((m + 2 : ℕ) : ℝ) + α)))
    (σ : Fin (m + 2) → ℝ) (hσ : ∀ i, σ i ∈ Set.Ioo 0 (α / ν)) :
    ∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovDyadicSet m δ)) (s : ↥(kolmogorovChentsovDyadicSet m δ)) (_ : r ≠ s),
        ENNReal.ofReal (|dist (X s ω) (X r ω) / ∑ i, |s.1 i - r.1 i| ^ σ i| ^ ν)) ∂μ ≤
      ENNReal.ofReal (A * (∑ i, (2 : ℝ) ^ (σ i + 1) /
        ((1 - (2 : ℝ) ^ (σ i - α / ν)) * (1 - (2 : ℝ) ^ (-(α / ν))))) ^ ν) := by
  classical
  have hd : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by norm_num
  have hv : 0 < ν := by linarith
  have hv1 : 1 ≤ ν := by linarith
  have hmax : max ν 1 = ν := max_eq_left hv1
  obtain ⟨x, hx⟩ := kcDyadicSet_nonempty hδ
  let x₀ : ↥(kolmogorovChentsovDyadicSet m δ) := ⟨x, hx⟩
  -- The largest admissible order gives a lower bound for every pair-scale denominator.
  let s : ℝ := Finset.univ.sup' Finset.univ_nonempty σ
  have hsle (i) : σ i ≤ s := Finset.le_sup' σ (Finset.mem_univ i)
  have hsex : ∃ i, σ i = s := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty σ
    exact ⟨i, hi.symm⟩
  have hs : s ∈ Set.Ioo 0 (α / ν) := by
    obtain ⟨i, hi⟩ := hsex
    rw [← hi]
    exact hσ i
  let q : ℝ := (2 : ℝ) ^ (-(α / ν))
  let t : ℝ := (2 : ℝ) ^ s
  let a : ℝ := A ^ (1 / ν)
  let c : ℝ := ((2 : ℝ) ^ (m + 1)) ^ (1 / ν)
  let d : ℝ := ((((m + 2 : ℕ) : ℝ) / 2) * (3 / 2 : ℝ) ^ (m + 1)) ^ (1 / ν)
  let B : ℝ := ((m + 2 : ℕ) : ℝ) * c + 2 * d * (q / (1 - q))
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (div_pos hα hv))
  have ht0 : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ha : 0 ≤ a := Real.rpow_nonneg hA _
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hdn : 0 ≤ d := by dsimp [d]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have har : a ^ ν = A := by
    dsimp [a]
    rw [← Real.rpow_mul hA, one_div_mul_cancel hv.ne', Real.rpow_one]
  have hcr : c ^ ν = (2 : ℝ) ^ (m + 1) := by
    dsimp [c]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hv.ne', Real.rpow_one]
  have hdr : d ^ ν = (((m + 2 : ℕ) : ℝ) / 2) * (3 / 2 : ℝ) ^ (m + 1) := by
    dsimp [d]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hv.ne', Real.rpow_one]
  have hqp (n : ℕ) : (q ^ n) ^ ν = (2 : ℝ) ^ (-((n : ℝ) * α)) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  -- Edge and link moment roots decay at the common ratio `q = 2^(-α/ν)`.
  let e : ℕ → ℝ := fun n => a * c * q ^ n
  let w : ℕ → ℝ := fun n => a * d * q ^ (n + 1)
  let w' : ℕ → ℝ := fun n => (t ^ (n + 1))⁻¹
  have he (n) : 0 ≤ e n := by dsimp [e]; positivity
  have hw (n) : 0 ≤ w n := by dsimp [w]; positivity
  have hws : Summable w := by
    convert (summable_geometric_of_lt_one hq0.le hq1).mul_left (a * d * q) using 1
    funext n
    dsimp [w]
    rw [pow_succ]
    ring
  have hepow (n) : e n ^ max ν 1 = A * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-((n : ℝ) * α)) := by
    rw [hmax]
    dsimp [e]
    rw [Real.mul_rpow (mul_nonneg ha hc) (by positivity), Real.mul_rpow ha hc, har, hcr, hqp]
  have hwpow (n) : w n ^ max ν 1 = A * ((((m + 2 : ℕ) : ℝ) / 2) * (3 / 2 : ℝ) ^ (m + 1)) *
      (2 : ℝ) ^ (-(((n : ℝ) + 1) * α)) := by
    rw [hmax]
    dsimp [w]
    rw [Real.mul_rpow (mul_nonneg ha hdn) (by positivity), Real.mul_rpow ha hdn, har, hdr, hqp]
    norm_cast
  -- Apply the increment hypothesis and the corrected full-box edge and link counts.
  have hE (n) (i) : ∫⁻ ω, kcEdgeSup m δ (fun _ => n) (fun x => kcExtend X x₀ x ω) i ^ ν ∂μ ≤
      ENNReal.ofReal (e n ^ max ν 1) := by
    refine (lintegral_kcEdgeSup_rpow_le X hX x₀ hA hv (fun _ => ((m + 2 : ℕ) : ℝ) + α)
      (fun _ => by positivity) hmom (fun _ => n) i).trans ?_
    rw [hepow]
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (kc_iso_edge_le m n i (α := α)) hA
  have hW (n) : ∫⁻ ω, kcLinkSup m δ (fun n _ => n) (fun x => kcExtend X x₀ x ω) n ^ ν ∂μ ≤
      ENNReal.ofReal (w n ^ max ν 1) := by
    refine (lintegral_kcLinkSup_rpow_le X hX x₀ hA hv (fun _ => ((m + 2 : ℕ) : ℝ) + α)
      hmom (fun n _ => n) n).trans ?_
    rw [hwpow]
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (kc_iso_link_sum_le m n hα) hA
  -- A coordinate exceeding the next grid size supplies the denominator lower bound.
  have hw' (n) : 0 < w' n := by dsimp [w']; positivity
  have hden : ∀ r ∈ kolmogorovChentsovIndexSet m δ, ∀ u ∈ kolmogorovChentsovIndexSet m δ, ∀ (n : ℕ) (i : Fin (m + 2)),
      1 / 2 ^ (n + 1) < |r i - u i| → w' n ≤ ∑ j, |u j - r j| ^ σ j := by
    intro r _ u _ n i hi
    have hb0 : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
    have hb1 : (1 / 2 ^ (n + 1) : ℝ) ≤ 1 := by
      exact div_le_one₀ (by positivity) |>.mpr (one_le_pow₀ (by norm_num))
    have hid : w' n = (1 / 2 ^ (n + 1) : ℝ) ^ s := by
      dsimp [w', t]
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 2
      ring
    rw [hid]
    calc
      _ ≤ (1 / 2 ^ (n + 1) : ℝ) ^ σ i :=
        Real.rpow_le_rpow_of_exponent_ge hb0 hb1 (hsle i)
      _ ≤ |u i - r i| ^ σ i := by
        rw [abs_sub_comm] at hi
        exact Real.rpow_le_rpow hb0.le hi.le (hσ i).1.le
      _ ≤ _ := Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg (u j - r j)) (σ j)) (Finset.mem_univ i)
  -- Integrate the deterministic parent-chain bound, then evaluate its link tail.
  have H := kc_lintegral_dyadic_sup_le X hX x₀ hv (L := fun n _ => n)
    (fun _ => rfl) (fun _ _ => Nat.le_succ _) (fun _ _ => le_rfl)
    e w he hw hws hE hW σ w' hw' hden
  have htail (n : ℕ) : (∑' k, w (n + k)) = a * d * q ^ n * (q / (1 - q)) := by
    have hh (k : ℕ) : w (n + k) = (a * d * q ^ n * q) * q ^ k := by
      dsimp [w]
      rw [pow_succ, pow_add]
      ring
    simp_rw [hh]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
    ring
  have hchain (n : ℕ) : ((m + 2 : ℕ) : ℝ) * e n + 2 * ∑' k, w (n + k) = a * B * q ^ n := by
    rw [htail]
    dsimp [e, B]
    ring
  -- After dividing by the pair-scale denominator, the remaining scale sum is geometric.
  let z : ℝ := ((2 : ℝ) ^ (s - α / ν)) ^ ν
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z < 1 := Real.rpow_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hs.2)) hv
  have hz : z = (t * q) ^ ν := by
    dsimp [z, t, q]
    rw [← Real.rpow_add (by norm_num)]
    congr 2
  have hterm (n : ℕ) : (w' n)⁻¹ ^ ν *
      ((((m + 2 : ℕ) : ℝ) * e n + 2 * ∑' k, w (n + k)) ^ max ν 1) =
      (A * B ^ ν * t ^ ν) * z ^ n := by
    rw [hchain, hmax]
    dsimp [w']
    rw [inv_inv, Real.mul_rpow (mul_nonneg ha hB) (by positivity), Real.mul_rpow ha hB, har,
      pow_succ, Real.mul_rpow (by positivity : 0 ≤ t ^ n) ht0.le,
      ← Real.rpow_pow_comm ht0.le, ← Real.rpow_pow_comm hq0.le, hz,
      Real.mul_rpow ht0.le hq0.le, mul_pow]
    ring
  have hsum : (∑' n, ENNReal.ofReal ((w' n)⁻¹ ^ ν) *
      ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) * e n + 2 * ∑' k, w (n + k)) ^ max ν 1)) =
      ENNReal.ofReal (A * B ^ ν * t ^ ν / (1 - z)) := by
    have heq (n : ℕ) : ENNReal.ofReal ((w' n)⁻¹ ^ ν) *
        ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) * e n + 2 * ∑' k, w (n + k)) ^ max ν 1) =
        ENNReal.ofReal ((A * B ^ ν * t ^ ν) * z ^ n) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr (hw' n).le) _), hterm]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one hz0 hz1).mul_left (A * B ^ ν * t ^ ν)),
      tsum_mul_left, tsum_geometric_of_lt_one hz0 hz1]
    congr 1
  -- Compare the summed chain coefficient with the precise constant in `kolm-c-4`.
  refine H.trans (hsum.le.trans (ENNReal.ofReal_le_ofReal ?_))
  have ht : t ^ ν = (2 : ℝ) ^ (s * ν) := by dsimp [t]; rw [← Real.rpow_mul (by norm_num)]
  calc
    _ = A * (B ^ ν * (2 : ℝ) ^ (s * ν) / (1 - z)) := by rw [ht]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (kc_iso_numeric hα hν' hσ hsex hsle) hA


end GreensCDRP

end
