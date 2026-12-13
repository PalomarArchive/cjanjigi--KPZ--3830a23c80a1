module

public import KPZErgodicity.Main.Green.StationaryMeanLogRemainder
public import KPZErgodicity.Main.Green.StationaryMeanWalshVariance
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # The tested stationary Brownian height slope

Source: `SHE`, `lm:stat`, lane B repair 1. The original tested-mass
expansion identifies the short-time height slope. Additivity then gives
the mean at every nonnegative elapsed time.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZErgodicity

local instance : ENNReal.HolderTriple 4 4 2 :=
  ENNReal.HolderTriple.of_toReal (by constructor <;> norm_num)

private theorem abs_integral_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) {b : ℝ} (hb : 0 ≤ b)
    (h : eLpNorm f 1 μ ≤ ENNReal.ofReal b) : |∫ p, f p ∂μ| ≤ b := by
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  calc
    ENNReal.ofReal |∫ p, f p ∂μ| = ‖∫ p, f p ∂μ‖ₑ :=
      (Real.enorm_eq_ofReal_abs _).symm
    _ ≤ ∫⁻ p, ‖f p‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm f 1 μ := (eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable).symm
    _ ≤ _ := h

private theorem abs_integral_mul_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hfn : eLpNorm f 2 μ ≤ ENNReal.ofReal b)
    (hgn : eLpNorm g 2 μ ≤ ENNReal.ofReal c) :
    |∫ p, f p * g p ∂μ| ≤ b * c := by
  apply abs_integral_bound (hf.integrable_mul hg) (mul_nonneg hb hc)
  exact (eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable).trans
    ((mul_le_mul' hfn hgn).trans_eq (ENNReal.ofReal_mul hb).symm)

private theorem square_error_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hfn : eLpNorm f 2 μ ≤ ENNReal.ofReal b)
    (hgn : eLpNorm g 2 μ ≤ ENNReal.ofReal c) :
    |(∫ p, (f p + g p) ^ 2 ∂μ) - ∫ p, g p ^ 2 ∂μ| ≤ b ^ 2 + 2 * b * c := by
  have hs : (∫ p, (f p + g p) ^ 2 ∂μ) - (∫ p, g p ^ 2 ∂μ) =
      (∫ p, f p * f p ∂μ) + 2 * ∫ p, f p * g p ∂μ := by
    have he : (fun p => (f p + g p) ^ 2) =
        (fun p => f p * f p + 2 * (f p * g p) + g p ^ 2) := by
      funext p
      ring
    have hff : Integrable (fun p => f p * f p) μ := hf.integrable_mul hf
    have hfg : Integrable (fun p => f p * g p) μ := hf.integrable_mul hg
    rw [he, integral_add (f := fun p => f p * f p + 2 * (f p * g p))
      (g := fun p => g p ^ 2) (hff.add (hfg.const_mul 2)) hg.integrable_sq,
      integral_add (f := fun p => f p * f p) (g := fun p => 2 * (f p * g p))
        hff (hfg.const_mul 2),
      integral_const_mul]
    ring
  rw [hs]
  calc
    _ ≤ |∫ p, f p * f p ∂μ| + |2 * ∫ p, f p * g p ∂μ| := abs_add_le _ _
    _ ≤ b * b + 2 * (b * c) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add (abs_integral_mul_bound hf hf hb hb hfn hfn)
        (mul_le_mul_of_nonneg_left (abs_integral_mul_bound hf hg hb hc hfn hgn)
          (by norm_num))
    _ = _ := by ring

private theorem additive_mean_eq_slope_mul_time
    (v : Ici (0 : ℝ) → ℝ) (hzero : v ⟨0, le_rfl⟩ = 0)
    (hadd : ∀ t r : Ici (0 : ℝ), v ⟨t + r, add_nonneg t.2 r.2⟩ = v t + v r)
    (L : ℝ)
    (hlim : Tendsto (fun t : Ioc (0 : ℝ) 1 => v ⟨t, t.2.1.le⟩ / t)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 L))
    (s : Ici (0 : ℝ)) : v s = s * L := by
  classical
  -- Additivity gives the exact integer subdivision identity.
  have hnat (n : ℕ) (t : Ici (0 : ℝ)) :
      v ⟨(n : ℝ) * t, mul_nonneg (Nat.cast_nonneg n) t.2⟩ = (n : ℝ) * v t := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul] using hzero
    | succ n ih =>
      have he : (⟨((n + 1 : ℕ) : ℝ) * t,
          mul_nonneg (Nat.cast_nonneg (n + 1)) t.2⟩ : Ici (0 : ℝ)) =
          ⟨(n : ℝ) * t + t, add_nonneg (mul_nonneg (Nat.cast_nonneg n) t.2) t.2⟩ := by
        apply Subtype.ext
        simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [he, hadd ⟨(n : ℝ) * t, mul_nonneg (Nat.cast_nonneg n) t.2⟩ t,
        ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  by_cases hs : (s : ℝ) = 0
  · have he : s = (⟨0, le_rfl⟩ : Ici (0 : ℝ)) := Subtype.ext hs
    calc
      v s = v ⟨0, le_rfl⟩ := congrArg v he
      _ = 0 := hzero
      _ = (s : ℝ) * L := by rw [hs, zero_mul]
  have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.2 (Ne.symm hs)
  let q := fun n : ℕ => (s : ℝ) / (n + 1 : ℕ)
  have hqpos (n : ℕ) : 0 < q n := div_pos hspos (by exact_mod_cast Nat.succ_pos n)
  have hqzero : Tendsto q atTop (𝓝 (0 : ℝ)) :=
    (tendsto_const_div_atTop_nhds_zero_nat (s : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hqright : Tendsto q atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqzero, Eventually.of_forall hqpos⟩
  have hgood : ∀ᶠ n in atTop, q n ∈ Ioc (0 : ℝ) 1 :=
    hqright.eventually (Ioc_mem_nhdsGT zero_lt_one)
  -- Ignore finitely many subdivisions outside the unit time window.
  let z : ℕ → Ioc (0 : ℝ) 1 := fun n =>
    if h : q n ∈ Ioc (0 : ℝ) 1 then ⟨q n, h⟩ else ⟨1, by norm_num⟩
  have hzval : (fun n => (z n : ℝ)) =ᶠ[atTop] q := by
    filter_upwards [hgood] with n hn
    simp only [z, dite_eq_left hn, Subtype.coe_mk]
  have hz : Tendsto z atTop (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) :=
    tendsto_comap_iff.mpr (hqright.congr' hzval.symm)
  have hratio : (fun n => v ⟨z n, (z n).2.1.le⟩ / (z n : ℝ)) =ᶠ[atTop]
      (fun _ => v s / (s : ℝ)) := by
    filter_upwards [hgood] with n hn
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have he : (⟨((n + 1 : ℕ) : ℝ) * q n,
        mul_nonneg (Nat.cast_nonneg (n + 1)) (hqpos n).le⟩ : Ici (0 : ℝ)) = s := by
      apply Subtype.ext
      exact mul_div_cancel₀ _ hne
    have hv := hnat (n + 1) ⟨q n, (hqpos n).le⟩
    rw [he] at hv
    simp only [z, dite_eq_left hn, Subtype.coe_mk]
    change v ⟨q n, (hqpos n).le⟩ / ((s : ℝ) / (n + 1 : ℕ)) = v s / (s : ℝ)
    rw [hv]
    field_simp
  -- Uniqueness of the right-hand limit fixes the slope at every positive time.
  have hconstant : Tendsto (fun _ : ℕ => v s / (s : ℝ)) atTop (𝓝 L) :=
    (hlim.comp hz).congr' hratio
  have he : v s / (s : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds hconstant
  exact (div_eq_iff hs).mp he |>.trans (mul_comm L (s : ℝ))

section Model

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
  (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
  (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
  (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
  (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
  (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
  (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (hreg : ContDiff ℝ 2 φ)
  (a A : ℝ) (ha : 6 < a)
  (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
  (hφ₂ : ∀ x, |deriv (deriv φ) x| ≤ A * Real.exp (-a * |x|))

local notation "μ₀" => P.prod BM
local notation "R" => (fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (Prod.snd p x))
local notation "Lφ" => (fun p : BrownianStartSample Ω =>
  (∫ x, deriv (deriv φ) x * Real.exp (Prod.snd p x)) / (2 * R p))
local notation "Vφ" => (fun p : BrownianStartSample Ω =>
  (∫ x, (φ x) ^ 2 * Real.exp (2 * Prod.snd p x)) / (R p) ^ 2)

include hW hZ hBM hUm hU hφpos hreg ha hφ hφ₂

/-- The expected stationary Brownian height divided by positive elapsed
time tends to the tested drift coefficient minus half the tested variance
coefficient, on the original product probability; `SHE`, `lm:stat`, lane B
repair 1. Both coefficient ratios and every height readout are integrable. -/
theorem stationary_brownian_start_tested_slope :
    (∀ᵐ p ∂μ₀, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧ 0 < R p ∧
      Integrable (fun x => deriv (deriv φ) x * Real.exp (p.2 x)) ∧
      Integrable (fun x => (φ x) ^ 2 * Real.exp (2 * p.2 x))) ∧
    Integrable Lφ μ₀ ∧ Integrable Vφ μ₀ ∧
    (∀ t : Ici (0 : ℝ),
      Integrable (fun p => Real.log (brownianStartValue 0 (U p) t t.2 0)) μ₀) ∧
    Tendsto (fun t : Ioc (0 : ℝ) 1 =>
      (∫ p, Real.log (brownianStartValue 0 (U p) t t.2.1.le 0) ∂μ₀) / t)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 ((∫ p, Lφ p ∂μ₀) - (1 / 2) * ∫ p, Vφ p ∂μ₀)) := by
  classical
  let T := Ioc (0 : ℝ) 1
  let F : Filter T := Filter.comap Subtype.val (𝓝[>] (0 : ℝ))
  let D := fun (t : T) (p : BrownianStartSample Ω) => ∫ x, φ x *
    ((∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)) - Real.exp (p.2 x))
  let Q := fun (t : T) p =>
    (∫ x, φ x * brownianStartValue 0 (U p) t t.2.1.le x) / R p
  let Δ := fun t p => Q t p - 1
  have htime : Tendsto (fun t : T => (t : ℝ)) F (𝓝 (0 : ℝ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  obtain ⟨hLdom, hLi, hDi, hDL1⟩ := stationary_brownian_start_normalized_drift_tendsto_L1
    P W hW Z hZ BM hBM U hUm hU φ hφpos hreg a A ha hφ hφ₂
  obtain ⟨J, hJ, hexp⟩ := stationary_brownian_start_tested_mass_normalized_moments
    P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ
  let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
  let G := KPZInvariance.initialFiltration μ₀ (fun h p => W h p.1) X₀ 0
  -- Keep the actual Walsh witness and its common pathwise mass identity.
  have hex (t : T) : ∃ X : GreensCDRP.walshDomain μ₀ 0 G,
      ((X : Lp ℝ 2 ((μ₀).prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[(μ₀).prod volume] (fun z => if hs : z.2.1 ∈ Ioo 0 (t : ℝ) then
          (∫ x, φ x * GreensCDRP.heat (t - z.2.1) (x - z.2.2)) *
            brownianStartValue 0 (U z.1) z.2.1 hs.1.le z.2.2 else 0) ∧
      (∀ᵐ p ∂μ₀, 0 < R p ∧
        (∫ x, φ x * brownianStartValue 0 (U p) t t.2.1.le x) - R p = D t p + (J X) p) ∧
      Integrable (fun p => (J X : BrownianStartSample Ω → ℝ) p / R p) μ₀ ∧
      (∫ p, (J X : BrownianStartSample Ω → ℝ) p / R p ∂μ₀) = 0 := by
    obtain ⟨_, X, _, hX, _, _, hp, hMi, hMzero, _⟩ := hexp t t.2.1 t.2.2
    exact ⟨X, hX, hp.mono (fun _ hp => ⟨hp.2.2.2.1, hp.2.2.2.2.2⟩), hMi, hMzero⟩
  choose X hX hpath hMi hMzero using hex
  let M := fun (t : T) p => (J (X t) : BrownianStartSample Ω → ℝ) p / R p
  have heq (t : T) : Δ t =ᵐ[μ₀] fun p => D t p / R p + M t p := by
    filter_upwards [hpath t] with p hp
    dsimp only [Δ, Q, M]
    rw [← add_div]
    rw [← hp.2]
    field_simp [hp.1.ne']
  -- Apply normalized variance convergence to these same original representatives.
  let Xall := fun t : ℝ => if ht : t ∈ Ioc (0 : ℝ) 1 then X ⟨t, ht⟩ else 0
  have hXall (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) := hX (⟨t, ht, ht1⟩ : T)
  have hvar := stationary_brownian_start_normalized_walsh_variance_tendsto
    P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ J hJ Xall
    (by
      intro t ht ht1
      simp only [Xall, dite_eq_left (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, ht1⟩)]
      filter_upwards [hXall t ht ht1] with z hz
      rw [hz]
      by_cases hs : z.2.1 ∈ Ioo 0 t
      · simp only [dite_eq_left hs]
      · simp only [dite_eq_right hs])
  have hvariance : Tendsto (fun t : T => (∫ p, M t p ^ 2 ∂μ₀) / t) F
      (𝓝 (∫ p, Vφ p ∂μ₀)) := by
    have hv := hvar.2.2.2.comp (tendsto_comap : Tendsto (Subtype.val : T → ℝ) F (𝓝[>] 0))
    exact hv.congr fun t => by
      have ht : 0 < (t : ℝ) ∧ (t : ℝ) ≤ 1 := t.2
      have htmem : (t : ℝ) ∈ Ioc (0 : ℝ) 1 := t.2
      dsimp only [Function.comp_apply]
      rw [ite_eq_left ht]
      dsimp only [Xall]
      rw [dite_eq_left htmem]
  -- L12 drift and Walsh estimates, followed by L4 monotonicity and Holder.
  obtain ⟨CD, hCD, hD⟩ := stationary_brownian_start_drift_memLp_twelve
    P W hW Z hZ BM hBM U hUm hU φ hφpos hreg a A ha hφ hφ₂
  obtain ⟨CM, hCM, hM⟩ := stationary_brownian_start_tested_walsh_moment_bound
    φ hφpos a A ha hφ
  have hInv := (StationaryMean.brownian_initial_tested_mass_inv_memLp_four
    P BM hBM φ hφpos a A (by linarith only [ha]) hφ).2
  let k := (eLpNorm (fun p => (R p)⁻¹) 4 μ₀).toReal
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hkn : eLpNorm (fun p => (R p)⁻¹) 4 μ₀ = ENNReal.ofReal k :=
    (ENNReal.ofReal_toReal hInv.eLpNorm_ne_top).symm
  have hnorm (t : T) :
      MemLp (fun p => D t p / R p) 2 μ₀ ∧
      eLpNorm (fun p => D t p / R p) 2 μ₀ ≤ ENNReal.ofReal ((CD * k) * t) ∧
      MemLp (M t) 2 μ₀ ∧
      eLpNorm (M t) 2 μ₀ ≤ ENNReal.ofReal ((CM * k) * Real.sqrt t) := by
    obtain ⟨_, _, hDm, hDn⟩ := hD t t.2.1 t.2.2
    obtain ⟨hMm, hMn⟩ := (hM Ω P W hW Z hZ BM hBM U hUm hU J hJ
      t t.2.1 t.2.2).2 (X t) (hX t)
    have hD4 : MemLp (D t) 4 μ₀ := hDm.mono_exponent (by norm_num)
    have hM4 : MemLp (J (X t) : BrownianStartSample Ω → ℝ) 4 μ₀ :=
      hMm.mono_exponent (by norm_num)
    have hbound (f : BrownianStartSample Ω → ℝ) (hf : MemLp f 4 μ₀) (b : ℝ)
        (hb : 0 ≤ b) (hfn : eLpNorm f 4 μ₀ ≤ ENNReal.ofReal b) :
        eLpNorm (fun p => f p / R p) 2 μ₀ ≤ ENNReal.ofReal (b * k) := by
      simp only [div_eq_mul_inv]
      exact (eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable
        hInv.aestronglyMeasurable).trans ((mul_le_mul' hfn hkn.le).trans_eq
          (ENNReal.ofReal_mul hb).symm)
    refine ⟨by simpa only [div_eq_mul_inv] using hD4.fun_mul hInv, ?_,
      by simpa only [M, div_eq_mul_inv] using hM4.fun_mul hInv, ?_⟩
    · convert hbound (D t) hD4 (CD * t) (mul_nonneg hCD.le t.2.1.le)
        ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (4 : ℝ≥0∞) ≤ 12)).trans hDn)
        using 1
      congr 1
      ring
    · have hn : eLpNorm (J (X t) : BrownianStartSample Ω → ℝ) 4 μ₀ ≤
          ENNReal.ofReal (CM * Real.sqrt t) :=
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (4 : ℝ≥0∞) ≤ 12)).trans
          (hMn.trans_eq (ENNReal.ofReal_mul hCM.le).symm)
      convert hbound _ hM4 (CM * Real.sqrt t) (by positivity) hn using 1
      congr 1
      ring
  -- Centering leaves exactly the normalized drift in the first moment.
  have hfirst (t : T) : (∫ p, Δ t p ∂μ₀) / t = ∫ p, D t p / (t * R p) ∂μ₀ := by
    rw [integral_congr_ae (heq t), integral_add ((hnorm t).1.integrable (by norm_num))
      (hMi t), hMzero t, add_zero, ← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by dsimp only; rw [div_div, mul_comm (R p)]
  have hdrift : Tendsto (fun t : T => (∫ p, Δ t p ∂μ₀) / t) F
      (𝓝 (∫ p, Lφ p ∂μ₀)) := by
    have h := hDL1.comp (tendsto_comap : Tendsto (Subtype.val : T → ℝ) F (𝓝[>] 0))
    have hd : Tendsto (fun t : T => ∫ p, D t p / (t * R p) ∂μ₀) F
        (𝓝 (∫ p, Lφ p ∂μ₀)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero_norm (a := fun t : T => ∫ p, |D t p / (t * R p) - Lφ p| ∂μ₀) _ h
      intro t
      rw [norm_norm, ← integral_sub (hDi t t.2.1 t.2.2).2 hLi]
      exact norm_integral_le_integral_norm _
    exact hd.congr fun t => (hfirst t).symm
  -- The square drift is O(t²), and Cauchy–Schwarz makes the mixed term O(t sqrt(t)).
  have hsquare : Tendsto (fun t : T =>
      ((∫ p, Δ t p ^ 2 ∂μ₀) - ∫ p, M t p ^ 2 ∂μ₀) / t) F (𝓝 0) := by
    apply squeeze_zero_norm (a := fun t : T => (CD * k) ^ 2 * t +
      2 * (CD * k) * (CM * k) * Real.sqrt t)
    · intro t
      rw [Real.norm_eq_abs, abs_div, abs_of_pos t.2.1]
      apply (div_le_iff₀ t.2.1).mpr
      have hb := square_error_bound (hnorm t).1 (hnorm t).2.2.1
        (mul_nonneg (mul_nonneg hCD.le hk) t.2.1.le)
        (mul_nonneg (mul_nonneg hCM.le hk) (Real.sqrt_nonneg _))
        (hnorm t).2.1 (hnorm t).2.2.2
      have he : (∫ p, Δ t p ^ 2 ∂μ₀) = ∫ p, (D t p / R p + M t p) ^ 2 ∂μ₀ := by
        apply integral_congr_ae
        filter_upwards [heq t] with p hp
        rw [hp]
      rw [he]
      exact hb.trans_eq (by ring)
    · have hs := (Real.continuous_sqrt.tendsto 0).comp htime
      simpa only [Real.sqrt_zero, mul_zero, add_zero, Function.comp_apply] using
        (htime.const_mul ((CD * k) ^ 2)).add (hs.const_mul (2 * (CD * k) * (CM * k)))
  have hsecond : Tendsto (fun t : T => (∫ p, Δ t p ^ 2 ∂μ₀) / t) F
      (𝓝 (∫ p, Vφ p ∂μ₀)) := by
    have h := hsquare.add hvariance
    simpa only [zero_add, sub_div, sub_add_cancel] using h
  -- The exact logarithmic readout and its integrable Taylor remainder finish the limit.
  obtain ⟨_, _, hTaylor⟩ := stationary_brownian_start_tested_log_taylor
    P W hW Z hZ BM hBM U hUm hU φ hφpos hreg a A ha hφ hφ₂
  have hrem := (stationary_brownian_start_tested_log_remainder_div_time_tendsto
    P W hW Z hZ BM hBM U hUm hU φ hφpos hreg a A ha hφ hφ₂).2
  refine ⟨?_, hLi, hvar.2.1, ?_, ?_⟩
  · filter_upwards [hLdom, hvar.1] with p hp hq
    exact ⟨hp.1, hp.2.1, hp.2.2, hq.2.2⟩
  · intro t
    exact (stationary_brownian_start_height_integrable P W hW Z hZ BM hBM U hUm hU t 0).1
  · have h := (hdrift.sub (hsecond.const_mul (1 / 2))).add hrem
    simp only [add_zero] at h
    apply h.congr
    intro t
    have hread := (stationary_brownian_start_tested_log_height_readout
      P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ ⟨t, t.2.1.le⟩).2.2.2.2.2
    have ht := (hTaylor t t.2.1 t.2.2).2.2.2.2.2.2
    rw [← hread, ht]
    dsimp only [Δ, Q]
    ring

/-- The stationary Brownian height mean at each nonnegative elapsed time
is time times its tested slope; `SHE`, `lm:stat`, lane B repair 1.
The solution and product law are unchanged, and the spatial coefficients
and the height are retained with their integrability conditions. -/
theorem stationary_brownian_start_mean_eq_tested_slope_mul_time (s : Ici (0 : ℝ)) :
    (∀ᵐ p ∂μ₀, Integrable (fun x => φ x * Real.exp (p.2 x)) ∧ 0 < R p ∧
      Integrable (fun x => deriv (deriv φ) x * Real.exp (p.2 x)) ∧
      Integrable (fun x => (φ x) ^ 2 * Real.exp (2 * p.2 x))) ∧
    Integrable Lφ μ₀ ∧ Integrable Vφ μ₀ ∧
    Integrable (fun p => Real.log (brownianStartValue 0 (U p) s s.2 0)) μ₀ ∧
    (∫ p, Real.log (brownianStartValue 0 (U p) s s.2 0) ∂μ₀) =
      s * ((∫ p, Lφ p ∂μ₀) - (1 / 2) * ∫ p, Vφ p ∂μ₀) := by
  obtain ⟨hdom, hLi, hVi, hheight, hslope⟩ := stationary_brownian_start_tested_slope
    P W hW Z hZ BM hBM U hUm hU φ hφpos hreg a A ha hφ hφ₂
  refine ⟨hdom, hLi, hVi, hheight s, ?_⟩
  -- Use the pinned initial mean and the accepted additive mean identity.
  exact additive_mean_eq_slope_mul_time
    (fun t => ∫ p, Real.log (brownianStartValue 0 (U p) t t.2 0) ∂μ₀)
    (stationary_brownian_start_initial_mean P Z BM hBM U hU).2
    (fun t r => (stationary_brownian_start_mean_add P W hW Z hZ BM hBM U hUm hU t r).2.2.2)
    _ hslope s

end Model

end KPZErgodicity
