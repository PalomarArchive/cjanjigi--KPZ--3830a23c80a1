module

public import GreensCDRP.Continuity.KCChainMoment
public import GreensCDRP.Continuity.KCChainIntegral
public import GreensCDRP.Continuity.KCAnisoSums
import Mathlib.Tactic

/-!
# Anisotropic dyadic seminorm moments, uniform in the gap

For the corrected anisotropic form of `thm:KC(a)` (E7), choose levels
`L n i = ⌈nT/τ i⌉`, where `τ i = m+2+α i` and `T = ∑ i, τ i`. Full-box counts and
parent-link moments give a geometric scale sum. The resulting coefficient depends only
on `m`, `α`, `ν`, and the requested orders, so it is chosen before `δ` and the process.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u v

/-- Bound all admissible anisotropic dyadic seminorm moments with one coefficient function
chosen before the gap, target space, measure, and process (`thm:KC(a)`, E7). -/
theorem kc_aniso_dyadic_bound (m : ℕ) (α : Fin (m + 2) → ℝ) (ν : ℝ) (hα : ∀ i, 0 < α i)
    (hν : 0 < ν) :
    ∃ C : (Fin (m + 2) → ℝ) → ℝ,
    ∀ δ : ℝ, δ ∈ Set.Ico 0 1 →
    ∀ (S : Type u) [MetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S]
      [BorelSpace S],
    ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω),
    ∀ X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S, (∀ r, Measurable (X r)) →
    ∀ A : ℝ, 0 ≤ A →
      (∀ r s : ↥(kolmogorovChentsovDyadicSet m δ),
        ∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X r ω) ^ ν) ∂μ ≤
          ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ (((m + 2 : ℕ) : ℝ) + α i))) →
      ∀ σ : Fin (m + 2) → ℝ,
        (∀ i, σ i ∈ Set.Ioo 0 ((((m + 2 : ℕ) : ℝ) + α i) *
          (1 - ∑ j, (((m + 2 : ℕ) : ℝ) + α j)⁻¹) / ν)) →
        ∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovDyadicSet m δ)) (s : ↥(kolmogorovChentsovDyadicSet m δ)) (_ : r ≠ s),
            ENNReal.ofReal (|dist (X s ω) (X r ω) / ∑ i, |s.1 i - r.1 i| ^ σ i| ^ ν)) ∂μ ≤
          ENNReal.ofReal (A * C σ) := by
  classical
  let τ : Fin (m + 2) → ℝ := fun i => ((m + 2 : ℕ) : ℝ) + α i
  let T : ℝ := ∑ i, τ i
  let t : ℝ := T * ∑ i, (τ i)⁻¹
  -- Use Minkowski for `ν ≥ 1` and subadditivity for `ν < 1`; `ρ` encodes both cases.
  let ρ : ℝ := max ν 1
  let g : ℝ := (T - t) / ρ
  let β : (Fin (m + 2) → ℝ) → ℝ := fun σ =>
    Finset.univ.sup' Finset.univ_nonempty (fun i => T * σ i / τ i)
  let σmax : (Fin (m + 2) → ℝ) → ℝ := fun σ =>
    Finset.univ.sup' Finset.univ_nonempty σ
  let B : ℝ := ((m + 2 : ℕ) : ℝ) * (4 ^ (m + 2) : ℝ) ^ (1 / ρ) +
    2 * (((m + 2 : ℕ) : ℝ) * 4 ^ (m + 2) * 2 ^ t) ^ (1 / ρ) /
      (1 - 2 ^ (-g))
  -- All entries of this coefficient are fixed before introducing `δ`, `X`, and `A`.
  refine ⟨fun σ => B ^ ρ * 2 ^ ((σmax σ + β σ) * ν) /
    (1 - 2 ^ (-(T - t - β σ * ν))), ?_⟩
  intro δ hδ S _ _ _ _ Ω _ μ X hX A hA hmom σ hσ
  have hτ : ∀ i, 0 < τ i := by
    intro i
    dsimp [τ]
    have := hα i
    positivity
  have hT : 0 < T := Finset.sum_pos (fun i _ => hτ i) Finset.univ_nonempty
  have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_right ν 1)
  have ht : t < T := by
    have hh := kc_aniso_sum_inv_lt_one hα
    change T * (∑ i, (τ i)⁻¹) < T
    nlinarith
  have hg : 0 < g := div_pos (sub_pos.mpr ht) hρ
  -- The admissible orders leave a strictly positive exponent in the final scale sum.
  have hβ : β σ * ν < T - t := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => T * σ i / τ i)
    have hs := (hσ i).2
    change σ i < τ i * (1 - ∑ j, (τ j)⁻¹) / ν at hs
    have hs' := (lt_div_iff₀ hν).mp hs
    change β σ = T * σ i / τ i at hi
    rw [hi]
    have hmul := mul_lt_mul_of_pos_left hs' hT
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (hτ i)).mpr
    dsimp [t]
    nlinarith
  obtain ⟨x, hx⟩ := kcDyadicSet_nonempty (m := m) hδ
  let x₀ : ↥(kolmogorovChentsovDyadicSet m δ) := ⟨x, hx⟩
  -- Adapt the grid resolution to each coordinate exponent; take `ρ`-roots of moment bounds.
  let L : ℕ → Fin (m + 2) → ℕ := kcAnisoLevel m τ
  let e : ℕ → ℝ := fun n =>
    (A * 4 ^ (m + 2) * 2 ^ ((n : ℝ) * t) * 2 ^ (-((n : ℝ) * T))) ^ (1 / ρ)
  let w : ℕ → ℝ := fun n =>
    (A * (4 ^ (m + 2) * 2 ^ (((n : ℝ) + 1) * t) *
      ((m + 2 : ℕ) : ℝ) * 2 ^ (-((n : ℝ) * T)))) ^ (1 / ρ)
  let w' : ℕ → ℝ := fun n => 2 ^ (-((σmax σ + ((n : ℝ) + 1) * β σ)))
  have he : ∀ n, 0 ≤ e n := fun n => Real.rpow_nonneg (by positivity) _
  have hw : ∀ n, 0 ≤ w n := fun n => Real.rpow_nonneg (by positivity) _
  -- Full-box counts dominate the domain-restricted edge and parent-link sums uniformly in `δ`.
  have hE : ∀ n i, ∫⁻ ω,
      kcEdgeSup m δ (L n) (fun x => kcExtend X x₀ x ω) i ^ ν ∂μ ≤
        ENNReal.ofReal (e n ^ max ν 1) := by
    intro n i
    have hm := lintegral_kcEdgeSup_rpow_le X hX x₀ hA hν τ hτ hmom (L n) i
    have hb := kc_aniso_edge_le hτ n i
    apply hm.trans
    apply ENNReal.ofReal_le_ofReal
    have hroot : e n ^ max ν 1 =
        A * 4 ^ (m + 2) * 2 ^ ((n : ℝ) * t) * 2 ^ (-((n : ℝ) * T)) := by
      dsimp [e]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hρ.ne', Real.rpow_one]
    rw [hroot]
    convert mul_le_mul_of_nonneg_left hb hA using 1 <;> dsimp [L, T, t] <;> ring
  have hW : ∀ n, ∫⁻ ω,
      kcLinkSup m δ L (fun x => kcExtend X x₀ x ω) n ^ ν ∂μ ≤
        ENNReal.ofReal (w n ^ max ν 1) := by
    intro n
    have hm := lintegral_kcLinkSup_rpow_le X hX x₀ hA hν τ hmom L n
    apply hm.trans
    apply ENNReal.ofReal_le_ofReal
    have hroot : w n ^ max ν 1 =
        A * (4 ^ (m + 2) * 2 ^ (((n : ℝ) + 1) * t) *
          ((m + 2 : ℕ) : ℝ) * 2 ^ (-((n : ℝ) * T))) := by
      dsimp [w]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hρ.ne', Real.rpow_one]
    rw [hroot]
    exact mul_le_mul_of_nonneg_left (kc_aniso_link_sum_le hτ n) hA
  -- The link roots form a summable geometric sequence with ratio `2^(-g)`.
  have hq : 0 ≤ (2 : ℝ) ^ (-g) := by positivity
  have hq1 : (2 : ℝ) ^ (-g) < 1 :=
    (Real.rpow_lt_one_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
      (Or.inl ⟨by norm_num, by linarith⟩)
  have hwformula (n : ℕ) : w n =
      (A * 4 ^ (m + 2) * 2 ^ t * ((m + 2 : ℕ) : ℝ)) ^ (1 / ρ) *
        (2 ^ (-g)) ^ n := by
    have hb : A * (4 ^ (m + 2) * 2 ^ (((n : ℝ) + 1) * t) *
        ((m + 2 : ℕ) : ℝ) * 2 ^ (-((n : ℝ) * T))) =
        (A * 4 ^ (m + 2) * 2 ^ t * ((m + 2 : ℕ) : ℝ)) *
          2 ^ (-((n : ℝ) * (T - t))) := by
      rw [show -((n : ℝ) * (T - t)) = (n : ℝ) * t + -((n : ℝ) * T) by ring,
        Real.rpow_add (by norm_num),
        show ((n : ℝ) + 1) * t = t + (n : ℝ) * t by ring,
        Real.rpow_add (by norm_num)]
      ring
    dsimp [w]
    rw [hb, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    dsimp [g]
    ring
  have hws : Summable w := by
    change Summable (fun n => w n)
    simp_rw [hwformula]
    exact (summable_geometric_of_lt_one hq hq1).mul_left _
  -- The ceiling bound on `L` converts the failed next scale into a denominator lower bound.
  have hden : ∀ r ∈ kolmogorovChentsovIndexSet m δ, ∀ s ∈ kolmogorovChentsovIndexSet m δ,
      ∀ (n : ℕ) (i : Fin (m + 2)),
      1 / 2 ^ L (n + 1) i < |r i - s i| → w' n ≤ ∑ j, |s j - r j| ^ σ j := by
    intro r _ s _ n i hi
    apply le_trans _ (Finset.single_le_sum
      (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i))
    have hlev := kcAnisoLevel_lt hτ (n + 1) i
    have hb := Finset.le_sup' (Finset.mem_univ i)
      (f := fun i => T * σ i / τ i)
    have hmax := Finset.le_sup' (Finset.mem_univ i) (f := σ)
    have hp : 0 < σ i := (hσ i).1
    have hstep := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 1 / 2 ^ L (n + 1) i)
      hi.le hp.le
    rw [abs_sub_comm] at hstep
    apply le_trans _ hstep
    dsimp [w']
    rw [← Real.rpow_natCast, one_div, ← Real.rpow_neg (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [L] at *
    simp only [Nat.cast_add, Nat.cast_one] at hlev
    change T * σ i / τ i ≤ β σ at hb
    change σ i ≤ σmax σ at hmax
    have hmult := mul_le_mul_of_nonneg_right hlev.le hp.le
    have hnb := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    change (kcAnisoLevel m τ (n + 1) i : ℝ) * σ i ≤
      (((n : ℝ) + 1) * T / τ i + 1) * σ i at hmult
    have heq : (((n : ℝ) + 1) * T / τ i + 1) * σ i =
      ((n : ℝ) + 1) * (T * σ i / τ i) + σ i := by ring
    rw [heq] at hmult
    nlinarith
  -- Integrate the parent-chain estimate using the edge, link, and denominator bounds.
  have H := kc_lintegral_dyadic_sup_le X hX x₀ hν (kcAnisoLevel_zero m τ)
    (kcAnisoLevel_mono hτ) (le_kcAnisoLevel hτ) e w he hw hws hE hW σ w'
    (fun n => by dsimp [w']; positivity) hden
  let a : ℝ := A ^ (1 / ρ)
  let c : ℝ := (4 ^ (m + 2) : ℝ) ^ (1 / ρ)
  let d : ℝ := (((m + 2 : ℕ) : ℝ) * 4 ^ (m + 2) * 2 ^ t) ^ (1 / ρ)
  let q : ℝ := 2 ^ (-g)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hB : 0 ≤ B := by
    change 0 ≤ ((m + 2 : ℕ) : ℝ) * c + 2 * d / (1 - q)
    exact add_nonneg (mul_nonneg (by positivity) hc)
      (div_nonneg (mul_nonneg (by norm_num) hd) (sub_nonneg.mpr hq1.le))
  have har : a ^ ρ = A := by
    dsimp [a]
    rw [← Real.rpow_mul hA, one_div_mul_cancel hρ.ne', Real.rpow_one]
  have heformula (n : ℕ) : e n = a * c * q ^ n := by
    have hb : A * 4 ^ (m + 2) * 2 ^ ((n : ℝ) * t) * 2 ^ (-((n : ℝ) * T)) =
        (A * 4 ^ (m + 2)) * 2 ^ (-((n : ℝ) * (T - t))) := by
      rw [show -((n : ℝ) * (T - t)) = (n : ℝ) * t + -((n : ℝ) * T) by ring,
        Real.rpow_add (by norm_num)]
      ring
    dsimp [e, a, c, q]
    rw [hb, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hA (by positivity),
      ← Real.rpow_mul (by norm_num)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    dsimp [g]
    ring
  have hwformula' (n : ℕ) : w n = a * d * q ^ n := by
    rw [hwformula]
    change _ = A ^ (1 / ρ) *
      (((m + 2 : ℕ) : ℝ) * 4 ^ (m + 2) * 2 ^ t) ^ (1 / ρ) * (2 ^ (-g)) ^ n
    rw [← Real.mul_rpow hA (by positivity)]
    congr 2
    ring
  -- Sum the link tail and factor the complete chain into a coefficient times `q^n`.
  have htail (n : ℕ) : (∑' k, w (n + k)) = a * d * q ^ n / (1 - q) := by
    have hh (k : ℕ) : w (n + k) = (a * d * q ^ n) * q ^ k := by
      rw [hwformula', pow_add]
      ring
    simp_rw [hh]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1]
    ring
  have hchain (n : ℕ) : ((m + 2 : ℕ) : ℝ) * e n + 2 * ∑' k, w (n + k) =
      a * B * q ^ n := by
    rw [htail, heformula]
    change _ = a * (((m + 2 : ℕ) : ℝ) * c + 2 * d / (1 - q)) * q ^ n
    ring
  -- Raising the chain to `ρ` recovers the factor `A`; the normalized scale sum has ratio `z < 1`.
  let z : ℝ := 2 ^ (-(T - t - β σ * ν))
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by linarith)
  have hterm (n : ℕ) : (w' n)⁻¹ ^ ν *
      ((((m + 2 : ℕ) : ℝ) * e n + 2 * ∑' k, w (n + k)) ^ max ν 1) =
      (A * B ^ ρ * 2 ^ ((σmax σ + β σ) * ν)) * z ^ n := by
    rw [hchain]
    change _ * (a * B * q ^ n) ^ ρ = _
    rw [Real.mul_rpow (mul_nonneg ha hB) (by positivity), Real.mul_rpow ha hB, har]
    have hdenpow : (w' n)⁻¹ ^ ν =
        2 ^ ((σmax σ + ((n : ℝ) + 1) * β σ) * ν) := by
      dsimp [w']
      rw [← Real.rpow_neg (by norm_num), neg_neg, ← Real.rpow_mul (by norm_num)]
    have hqpow : (q ^ n) ^ ρ = 2 ^ (-((n : ℝ) * (T - t))) := by
      dsimp [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]
      congr 1
      dsimp [g]
      field_simp
    rw [hdenpow, hqpow]
    have hzpow : z ^ n = 2 ^ ((n : ℝ) * (-(T - t - β σ * ν))) := by
      dsimp [z]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [hzpow]
    have hexp : 2 ^ ((σmax σ + ((n : ℝ) + 1) * β σ) * ν) *
        2 ^ (-((n : ℝ) * (T - t))) =
        (2 : ℝ) ^ ((σmax σ + β σ) * ν) *
          2 ^ ((n : ℝ) * (-(T - t - β σ * ν))) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    calc
      _ = (A * B ^ ρ) * (2 ^ ((σmax σ + ((n : ℝ) + 1) * β σ) * ν) *
          2 ^ (-((n : ℝ) * (T - t)))) := by ring
      _ = _ := by rw [hexp]; ring
  have hsum : (∑' n, ENNReal.ofReal ((w' n)⁻¹ ^ ν) *
      ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) * e n + 2 * ∑' k, w (n + k)) ^ max ν 1)) =
      ENNReal.ofReal (A * B ^ ρ * 2 ^ ((σmax σ + β σ) * ν) / (1 - z)) := by
    have heq (n : ℕ) : ENNReal.ofReal ((w' n)⁻¹ ^ ν) *
        ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) * e n + 2 * ∑' k, w (n + k)) ^ max ν 1) =
        ENNReal.ofReal ((A * B ^ ρ * 2 ^ ((σmax σ + β σ) * ν)) * z ^ n) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (w' n)⁻¹ ^ ν), hterm]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one hz0 hz1).mul_left _),
      tsum_mul_left, tsum_geometric_of_lt_one hz0 hz1]
    congr 1
  -- Evaluate the geometric series to recover the coefficient chosen before `δ`.
  refine H.trans (hsum.le.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  dsimp [z]
  exact le_of_eq (by ring)


end GreensCDRP

end
