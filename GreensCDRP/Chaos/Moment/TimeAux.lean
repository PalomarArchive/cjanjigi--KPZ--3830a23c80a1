module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.Computations.Provider.BridgeSquareIntegral
import GreensCDRP.Computations.Provider.BridgeSquareTail
public import GreensCDRP.Chaos.Moment.KernelMoment

/-!
# Auxiliary estimates for CDRP time moments

The stochastic-integral estimate and the deterministic kernel bookkeeping in
arXiv:2208.11255v3, lem:thmoment. The gap comparison permits δ = 1, as in amended E12.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace GreensCDRP.Chaos.TimeMoment

/-- The sections of a difference of two classes on `Ω × ℝ²`. Auxiliary step for lem:thmoment. -/
private lemma ae_section_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (X Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      (fun ω => ((X - Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
        Ω × (ℝ × ℝ) → ℝ) (ω, q)) =ᵐ[P]
        fun ω => (X : Ω × (ℝ × ℝ) → ℝ) (ω, q) - (Y : Ω × (ℝ × ℝ) → ℝ) (ω, q) := by
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
    (ν := P)).quasiMeasurePreserving.ae (Lp.coeFn_sub X Y)
  exact Measure.ae_ae_of_ae_prod hswap

/-- `(T^{3/2} K² h^{1/7})^{p/2} = T^{3p/4} K^p h^{p/14}`. Auxiliary step for lem:thmoment. -/
lemma rpow_half_first {T K h p : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hh : 0 ≤ h) :
    (T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 7 : ℝ)) ^ (p / 2) =
      T ^ (3 * p / 4) * K ^ p * h ^ (p / 14) := by
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hT, ← Real.rpow_mul hh, ← Real.rpow_natCast K 2, ← Real.rpow_mul hK]
  congr 2 <;> push_cast <;> ring_nf

/-- Taking the `p/2` power of the gap kernel bound gives the gap moment exponents
`δ^{-3p/2} T^{3p/4} K^p h^{p/4}` in lem:thmoment. -/
lemma rpow_half_second {δ T K h p : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hh : 0 ≤ h) :
    (δ ^ (-3 : ℝ) * T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 2 : ℝ)) ^ (p / 2) =
      δ ^ (-3 * p / 2) * T ^ (3 * p / 4) * K ^ p * h ^ (p / 4) := by
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ, ← Real.rpow_mul hT,
    ← Real.rpow_mul hh, ← Real.rpow_natCast K 2, ← Real.rpow_mul hK]
  congr 2 <;> push_cast <;> ring_nf

/-- The normalized bridge kernel is measurable, as required for the stochastic-integral
estimate in lem:thmoment. -/
lemma measurable_bridge (a x : ℝ) :
    Measurable fun q : ℝ × ℝ => heat (a - q.1) (x - q.2) * heat q.1 q.2 / heat a x := by
  have hheat : ∀ f g : ℝ × ℝ → ℝ, Measurable f → Measurable g →
      Measurable fun q => heat (f q) (g q) :=
    fun f g hf hg => measurable_heat.comp (hf.prodMk hg)
  exact ((hheat _ _ (by fun_prop) (by fun_prop)).mul
    (hheat _ _ (by fun_prop) (by fun_prop))).div_const _

/-- Off the line `r = t`, the difference of the two truncated kernels splits at `t`. Auxiliary step for lem:thmoment. -/
private lemma indicator_increment_split {t h r : ℝ} (ht : 0 < t) (hh : 0 < h) (hr : r ≠ t)
    (a b : ℝ) :
    (Set.Ioo 0 (t + h)).indicator (fun _ => (1 : ℝ)) r * a -
        (Set.Ioo 0 t).indicator (fun _ => (1 : ℝ)) r * b =
      (Set.Ioo 0 t).indicator (fun _ => (1 : ℝ)) r * (a - b) +
        (Set.Ioo t (t + h)).indicator (fun _ => (1 : ℝ)) r * a := by
  rcases le_or_gt r 0 with h0 | h0
  · have n1 : r ∉ Set.Ioo 0 (t + h) := fun hm => (not_lt.mpr h0) hm.1
    have n2 : r ∉ Set.Ioo 0 t := fun hm => (not_lt.mpr h0) hm.1
    have n3 : r ∉ Set.Ioo t (t + h) := fun hm => (not_lt.mpr h0) (ht.trans hm.1)
    simp only [Set.indicator_of_notMem n1, Set.indicator_of_notMem n2,
      Set.indicator_of_notMem n3]
    ring
  rcases lt_or_gt_of_ne hr with h1 | h1
  · have m1 : r ∈ Set.Ioo 0 (t + h) := ⟨h0, by linarith⟩
    have m2 : r ∈ Set.Ioo 0 t := ⟨h0, h1⟩
    have n3 : r ∉ Set.Ioo t (t + h) := fun hm => (lt_asymm h1) hm.1
    simp only [Set.indicator_of_mem m1, Set.indicator_of_mem m2,
      Set.indicator_of_notMem n3]
    ring
  rcases lt_or_ge r (t + h) with h2 | h2
  · have m1 : r ∈ Set.Ioo 0 (t + h) := ⟨h0, h2⟩
    have n2 : r ∉ Set.Ioo 0 t := fun hm => (lt_asymm h1) hm.2
    have m3 : r ∈ Set.Ioo t (t + h) := ⟨h1, h2⟩
    simp only [Set.indicator_of_mem m1, Set.indicator_of_notMem n2,
      Set.indicator_of_mem m3]
    ring
  · have n1 : r ∉ Set.Ioo 0 (t + h) := fun hm => (not_lt.mpr h2) hm.2
    have n2 : r ∉ Set.Ioo 0 t := fun hm => (not_lt.mpr h2) (by linarith [hm.2])
    have n3 : r ∉ Set.Ioo t (t + h) := fun hm => (not_lt.mpr h2) hm.2
    simp only [Set.indicator_of_notMem n1, Set.indicator_of_notMem n2,
      Set.indicator_of_notMem n3]
    ring

/-- The sections of the difference of the mild integrands at `t + h` and at `t`. Auxiliary step for lem:thmoment. -/
lemma ae_section_increment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (V : ℝ → ℝ → Lp ℝ 2 P) {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (x : ℝ)
    (X₁ X₂ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
    (hX₁ : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      (fun ω => (X₁ : Ω × (ℝ × ℝ) → ℝ) (ω, q)) =ᵐ[P] fun ω =>
        (Set.Ioo 0 (t + h)).indicator (fun _ => (1 : ℝ)) q.1 *
          (heat (t + h - q.1) (x - q.2) * heat (q.1 - 0) (q.2 - 0) / heat (t + h - 0) (x - 0)) *
            (1 + V q.1 q.2 ω))
    (hX₂ : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      (fun ω => (X₂ : Ω × (ℝ × ℝ) → ℝ) (ω, q)) =ᵐ[P] fun ω =>
        (Set.Ioo 0 t).indicator (fun _ => (1 : ℝ)) q.1 *
          (heat (t - q.1) (x - q.2) * heat (q.1 - 0) (q.2 - 0) / heat (t - 0) (x - 0)) *
            (1 + V q.1 q.2 ω)) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      (fun ω => ((X₁ - X₂ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
        Ω × (ℝ × ℝ) → ℝ) (ω, q)) =ᵐ[P] fun ω =>
        ((Set.Ioo 0 t).indicator (fun _ => (1 : ℝ)) q.1 *
            (heat (t + h - q.1) (x - q.2) * heat q.1 q.2 / heat (t + h) x -
              heat (t - q.1) (x - q.2) * heat q.1 q.2 / heat t x) +
          (Set.Ioo t (t + h)).indicator (fun _ => (1 : ℝ)) q.1 *
            (heat (t + h - q.1) (x - q.2) * heat q.1 q.2 / heat (t + h) x)) *
          (1 + V q.1 q.2 ω) := by
  have hnull : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), q.1 ≠ t := by
    rw [Measure.volume_eq_prod, ae_iff]
    have hset : {a : ℝ × ℝ | ¬a.1 ≠ t} = {t} ×ˢ Set.univ := by
      ext q
      simp
    rw [hset, Measure.prod_prod, Real.volume_singleton, zero_mul]
  filter_upwards [ae_section_sub P X₁ X₂, hX₁, hX₂, hnull] with q hq hq₁ hq₂ hqt
  filter_upwards [hq, hq₁, hq₂] with ω hω hω₁ hω₂
  rw [hω, hω₁, hω₂]
  simp only [sub_zero]
  rw [← sub_mul, indicator_increment_split ht hh hqt]

/-- The integral of the squared increment kernel: the bridge increment on `(0, t)` plus the
tail on `(t, t + h)`. Auxiliary step for lem:thmoment. -/
lemma lintegral_increment_kernel_sq {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (x : ℝ)
    (hi1 : ∀ r ∈ Set.Ioo 0 t, Integrable (fun z : ℝ =>
      (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
        heat (t - r) (x - z) * heat r z / heat t x) ^ 2))
    (hi2 : IntegrableOn (fun r : ℝ => ∫ z : ℝ,
      (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
        heat (t - r) (x - z) * heat r z / heat t x) ^ 2) (Set.Ioo 0 t)) :
    ∫⁻ q, ENNReal.ofReal ((
        (Set.Ioo 0 t).indicator (fun _ => (1 : ℝ)) q.1 *
            (heat (t + h - q.1) (x - q.2) * heat q.1 q.2 / heat (t + h) x -
              heat (t - q.1) (x - q.2) * heat q.1 q.2 / heat t x) +
          (Set.Ioo t (t + h)).indicator (fun _ => (1 : ℝ)) q.1 *
            (heat (t + h - q.1) (x - q.2) * heat q.1 q.2 / heat (t + h) x)) ^ 2)
          ∂(volume : Measure (ℝ × ℝ)) ≤
      ENNReal.ofReal ((∫ r in Set.Ioo 0 t, ∫ z : ℝ,
        (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
          heat (t - r) (x - z) * heat r z / heat t x) ^ 2) + 4 * Real.sqrt h) := by
  set c₁ : ℝ × ℝ → ℝ := fun q => (Set.Ioo 0 t).indicator (fun _ => (1 : ℝ)) q.1 *
    (heat (t + h - q.1) (x - q.2) * heat q.1 q.2 / heat (t + h) x -
      heat (t - q.1) (x - q.2) * heat q.1 q.2 / heat t x) with hc₁
  set c₂ : ℝ × ℝ → ℝ := fun q => (Set.Ioo t (t + h)).indicator (fun _ => (1 : ℝ)) q.1 *
    (heat (t + h - q.1) (x - q.2) * heat q.1 q.2 / heat (t + h) x) with hc₂
  have hmc₁ : Measurable c₁ :=
    ((measurable_const.indicator measurableSet_Ioo).comp measurable_fst).mul
      ((measurable_bridge (t + h) x).sub (measurable_bridge t x))
  have hmc₂ : Measurable c₂ :=
    ((measurable_const.indicator measurableSet_Ioo).comp measurable_fst).mul
      (measurable_bridge (t + h) x)
  have hI0 : 0 ≤ ∫ r in Set.Ioo 0 t, ∫ z : ℝ,
      (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
        heat (t - r) (x - z) * heat r z / heat t x) ^ 2 :=
    integral_nonneg fun r => integral_nonneg fun z => sq_nonneg _
  -- Disjoint supports.
  have hsplit : ∫⁻ q, ENNReal.ofReal ((c₁ q + c₂ q) ^ 2) ∂(volume : Measure (ℝ × ℝ)) =
      ∫⁻ q, ENNReal.ofReal (c₁ q ^ 2) ∂(volume : Measure (ℝ × ℝ)) +
        ∫⁻ q, ENNReal.ofReal (c₂ q ^ 2) ∂(volume : Measure (ℝ × ℝ)) := by
    rw [← lintegral_add_left (hmc₁.pow_const 2).ennreal_ofReal]
    refine lintegral_congr fun q => ?_
    have h12 : c₁ q * c₂ q = 0 := by
      by_cases hq : q.1 ∈ Set.Ioo 0 t
      · have n2 : q.1 ∉ Set.Ioo t (t + h) := fun hm => (lt_asymm hq.2) hm.1
        simp only [hc₂, Set.indicator_of_notMem n2, zero_mul, mul_zero]
      · simp only [hc₁, Set.indicator_of_notMem hq, zero_mul]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    congr 1
    linear_combination 2 * h12
  -- The bridge increment on `(0, t)`.
  have hfirst : ∫⁻ q, ENNReal.ofReal (c₁ q ^ 2) ∂(volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
        (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
          heat (t - r) (x - z) * heat r z / heat t x) ^ 2) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hmc₁.pow_const 2).ennreal_ofReal.aemeasurable]
    have hslice : ∀ r : ℝ, ∫⁻ z, ENNReal.ofReal (c₁ (r, z) ^ 2) =
        (Set.Ioo 0 t).indicator (fun r => ENNReal.ofReal (∫ z : ℝ,
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)) r := by
      intro r
      by_cases hr : r ∈ Set.Ioo 0 t
      · rw [Set.indicator_of_mem hr, ofReal_integral_eq_lintegral_ofReal (hi1 r hr)
          (Filter.Eventually.of_forall fun z => sq_nonneg _)]
        refine lintegral_congr fun z => ?_
        simp only [hc₁, Set.indicator_of_mem hr, one_mul]
      · rw [Set.indicator_of_notMem hr]
        simp only [hc₁, Set.indicator_of_notMem hr, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, ENNReal.ofReal_zero, lintegral_zero]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal hi2
      (Filter.Eventually.of_forall fun r => integral_nonneg fun z => sq_nonneg _)]
  -- The tail on `(t, t + h)`.
  have htail : ∫⁻ q, ENNReal.ofReal (c₂ q ^ 2) ∂(volume : Measure (ℝ × ℝ)) ≤
      ENNReal.ofReal (4 * Real.sqrt h) := by
    obtain ⟨hj1, hj2, hj3, hj4⟩ := Provider.integral_bridge_sq_over_terminal_time_interval t h ht hh x
    rw [Measure.volume_eq_prod, lintegral_prod _ (hmc₂.pow_const 2).ennreal_ofReal.aemeasurable]
    have hslice : ∀ r : ℝ, ∫⁻ z, ENNReal.ofReal (c₂ (r, z) ^ 2) =
        (Set.Ioo t (t + h)).indicator (fun r => ENNReal.ofReal (∫ z : ℝ,
          heat (t + h - r) (x - z) ^ 2 * heat r z ^ 2 / heat (t + h) x ^ 2)) r := by
      intro r
      by_cases hr : r ∈ Set.Ioo t (t + h)
      · rw [Set.indicator_of_mem hr, ofReal_integral_eq_lintegral_ofReal (hj1 r hr)
          (Filter.Eventually.of_forall fun z => by positivity)]
        refine lintegral_congr fun z => ?_
        simp only [hc₂, Set.indicator_of_mem hr, one_mul]
        rw [div_pow, mul_pow]
      · rw [Set.indicator_of_notMem hr]
        simp only [hc₂, Set.indicator_of_notMem hr, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, ENNReal.ofReal_zero, lintegral_zero]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal hj2
      (Filter.Eventually.of_forall fun r => integral_nonneg fun z => by positivity), hj3]
    exact ENNReal.ofReal_le_ofReal hj4
  rw [hsplit, hfirst, ENNReal.ofReal_add hI0 (by positivity)]
  gcongr

/-- The integral of the squared bridge kernel on `(0, a)`. (`lem:int1`, used in `lem:thmoment`). -/
lemma lintegral_bridge_kernel_sq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫⁻ q, ENNReal.ofReal (((Set.Ioo 0 a).indicator (fun _ => (1 : ℝ)) q.1 *
        (heat (a - q.1) (x - q.2) * heat q.1 q.2 / heat a x)) ^ 2)
          ∂(volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (Real.sqrt (a * Real.pi) / 2) := by
  set c : ℝ × ℝ → ℝ := fun q => (Set.Ioo 0 a).indicator (fun _ => (1 : ℝ)) q.1 *
    (heat (a - q.1) (x - q.2) * heat q.1 q.2 / heat a x) with hc
  have hmc : Measurable c :=
    ((measurable_const.indicator measurableSet_Ioo).comp measurable_fst).mul
      (measurable_bridge a x)
  obtain ⟨hi1, hi2, hi3⟩ := Provider.integral_bridge_sq a ha x
  rw [Measure.volume_eq_prod, lintegral_prod _ (hmc.pow_const 2).ennreal_ofReal.aemeasurable]
  have hslice : ∀ r : ℝ, ∫⁻ z, ENNReal.ofReal (c (r, z) ^ 2) =
      (Set.Ioo 0 a).indicator (fun r => ENNReal.ofReal (∫ z : ℝ,
        heat (a - r) (x - z) ^ 2 * heat r z ^ 2 / heat a x ^ 2)) r := by
    intro r
    by_cases hr : r ∈ Set.Ioo 0 a
    · rw [Set.indicator_of_mem hr, ofReal_integral_eq_lintegral_ofReal (hi1 r hr)
        (Filter.Eventually.of_forall fun z => by positivity)]
      refine lintegral_congr fun z => ?_
      simp only [hc, Set.indicator_of_mem hr, one_mul]
      rw [div_pow, mul_pow]
    · rw [Set.indicator_of_notMem hr]
      simp only [hc, Set.indicator_of_notMem hr, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, ENNReal.ofReal_zero, lintegral_zero]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal hi2
    (Filter.Eventually.of_forall fun r => integral_nonneg fun z => by positivity), hi3]

/-- The constant of the first display. Auxiliary step for lem:thmoment. -/
lemma first_display_bound {T K h I₁ I₂ : ℝ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hh0 : 0 < h)
    (hh1 : h ≤ 1)
    (hI₁ : I₁ ≤ 10 * (2 * T) ^ (3 / 2 : ℝ) * (2 * K) ^ 2 * h ^ (1 / 7 : ℝ))
    (hI₂ : I₂ ≤ 4 * Real.sqrt h) :
    I₁ + I₂ ≤ 200 * (T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 7 : ℝ)) := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hT32 : 1 ≤ T ^ (3 / 2 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hh17 : Real.sqrt h ≤ h ^ (1 / 7 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by norm_num)
  have hh17' : 0 ≤ h ^ (1 / 7 : ℝ) := Real.rpow_nonneg hh0.le _
  have h2T : (2 * T) ^ (3 / 2 : ℝ) ≤ 4 * T ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hT0]
    gcongr
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hKh : 0 ≤ K ^ 2 * h ^ (1 / 7 : ℝ) := by positivity
  have e1 : 10 * (2 * T) ^ (3 / 2 : ℝ) * (2 * K) ^ 2 * h ^ (1 / 7 : ℝ) ≤
      160 * (T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 7 : ℝ)) := by
    have : 10 * (2 * T) ^ (3 / 2 : ℝ) * (2 * K) ^ 2 * h ^ (1 / 7 : ℝ) =
        40 * ((2 * T) ^ (3 / 2 : ℝ) * (K ^ 2 * h ^ (1 / 7 : ℝ))) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h2T hKh
    nlinarith
  have e2 : h ^ (1 / 7 : ℝ) ≤ T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 7 : ℝ) := by
    have h1 : 1 ≤ T ^ (3 / 2 : ℝ) * K ^ 2 := one_le_mul_of_one_le_of_one_le hT32 hK2
    nlinarith
  have hM0 : 0 ≤ T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 7 : ℝ) := by positivity
  linarith

/-- The constant of the second display. Auxiliary step for lem:thmoment. -/
lemma second_display_bound {δ T K h I₁ I₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : 1 ≤ T) (hK : 1 ≤ K) (hh0 : 0 < h)
    (hI₁ : I₁ ≤ 10 / δ ^ 3 * (2 * T) ^ (3 / 2 : ℝ) * (2 * K) ^ 2 * Real.sqrt h)
    (hI₂ : I₂ ≤ 4 * Real.sqrt h) :
    I₁ + I₂ ≤ 200 * (δ ^ (-3 : ℝ) * T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 2 : ℝ)) := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hT32 : 1 ≤ T ^ (3 / 2 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hδinv : 1 ≤ δ ^ (-3 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by norm_num)
  have hδeq : 10 / δ ^ 3 = 10 * δ ^ (-3 : ℝ) := by
    rw [Real.rpow_neg hδ0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have h2T : (2 * T) ^ (3 / 2 : ℝ) ≤ 4 * T ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hT0]
    gcongr
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  rw [← Real.sqrt_eq_rpow]
  have hs : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
  have hδ3 : 0 ≤ δ ^ (-3 : ℝ) := by positivity
  have hX : 0 ≤ δ ^ (-3 : ℝ) * (K ^ 2 * Real.sqrt h) := by positivity
  have e1 : 10 / δ ^ 3 * (2 * T) ^ (3 / 2 : ℝ) * (2 * K) ^ 2 * Real.sqrt h ≤
      160 * (δ ^ (-3 : ℝ) * T ^ (3 / 2 : ℝ) * K ^ 2 * Real.sqrt h) := by
    rw [hδeq]
    have : 10 * δ ^ (-3 : ℝ) * (2 * T) ^ (3 / 2 : ℝ) * (2 * K) ^ 2 * Real.sqrt h =
        40 * ((2 * T) ^ (3 / 2 : ℝ) * (δ ^ (-3 : ℝ) * (K ^ 2 * Real.sqrt h))) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h2T hX
    nlinarith
  have e2 : Real.sqrt h ≤ δ ^ (-3 : ℝ) * T ^ (3 / 2 : ℝ) * K ^ 2 * Real.sqrt h := by
    have h1 : 1 ≤ δ ^ (-3 : ℝ) * T ^ (3 / 2 : ℝ) * K ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hδinv hT32) hK2
    nlinarith
  have hM0 : 0 ≤ δ ^ (-3 : ℝ) * T ^ (3 / 2 : ℝ) * K ^ 2 * Real.sqrt h := by positivity
  linarith

/-- The constant of the first display at starting time zero. Auxiliary step for lem:thmoment. -/
lemma zero_start_bound {T K h : ℝ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hh0 : 0 < h)
    (hh1 : h ≤ 1) :
    Real.sqrt (h * Real.pi) / 2 ≤ 200 * (T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 7 : ℝ)) := by
  have hT32 : 1 ≤ T ^ (3 / 2 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hh17 : Real.sqrt h ≤ h ^ (1 / 7 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by norm_num)
  have hh17' : 0 ≤ h ^ (1 / 7 : ℝ) := Real.rpow_nonneg hh0.le _
  have hpi : Real.sqrt Real.pi ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_le_four]
  have e0 : Real.sqrt (h * Real.pi) / 2 ≤ Real.sqrt h := by
    rw [Real.sqrt_mul hh0.le]
    nlinarith [Real.sqrt_nonneg h, Real.sqrt_nonneg Real.pi]
  have h1 : 1 ≤ T ^ (3 / 2 : ℝ) * K ^ 2 := one_le_mul_of_one_le_of_one_le hT32 hK2
  have e2 : h ^ (1 / 7 : ℝ) ≤ T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 7 : ℝ) := by nlinarith
  have hM0 : 0 ≤ T ^ (3 / 2 : ℝ) * K ^ 2 * h ^ (1 / 7 : ℝ) := by positivity
  linarith

/-- The final comparison of constants. Auxiliary step for lem:thmoment. -/
lemma time_increment_moment_coefficient_le {p : ℝ} (hp0 : 0 < p) {cW : ℝ≥0∞} (hcWtop : cW ≠ ∞)
    (β M : ℝ) (hM : 0 ≤ M) (D e : ℝ≥0∞)
    (he : e ≤ cW ^ (p / 2) * (ENNReal.ofReal (200 * M) ^ (p / 2) * D)) :
    ‖β‖ₑ ^ p * e ≤
      ENNReal.ofReal (((cW.toReal * 200) ^ (p / 2) + 1) * |β| ^ p * M ^ (p / 2)) * D := by
  calc ‖β‖ₑ ^ p * e ≤ ‖β‖ₑ ^ p * (cW ^ (p / 2) * (ENNReal.ofReal (200 * M) ^ (p / 2) * D)) := by
        gcongr
    _ = ENNReal.ofReal ((cW.toReal * 200) ^ (p / 2) * |β| ^ p * M ^ (p / 2)) * D := by
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
          ← ENNReal.ofReal_toReal hcWtop,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
          Real.mul_rpow ENNReal.toReal_nonneg (by norm_num),
          Real.mul_rpow (by norm_num) hM]
        simp only [← mul_assoc]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
    _ ≤ _ := by
        gcongr
        linarith

end GreensCDRP.Chaos.TimeMoment

end
