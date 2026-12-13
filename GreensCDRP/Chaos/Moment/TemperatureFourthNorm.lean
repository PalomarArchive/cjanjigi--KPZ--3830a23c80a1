module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import GreensCDRP.Walsh.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import GreensCDRP.Analysis.MomentMildApproximation
import GreensCDRP.MeasureTheory.MomentNorm
import GreensCDRP.MeasureTheory.MomentRootMeasurable
import GreensCDRP.Walsh.MomentInequality
import GreensCDRP.WalshChaos.ChaosSumMoment
import GreensCDRP.Chaos.Law.Root
import Mathlib.Tactic

/-!
# Norm and approximation steps for CDRP temperature increments

Preparations for `lem:betamoment` with the approved E1 correction: approximate the
mild-integrand difference, apply the Walsh moment inequality, and use the joint
shear law. Positive moment bounds give finite squared seminorms on a time interval.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace GreensCDRP.Chaos.TemperatureMoment

private lemma mixed_norm_smul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] (p : ENNReal) (c : ℝ)
    (Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
    walshMNormSq P p (c • Y) = ‖c‖ₑ ^ 2 * walshMNormSq P p Y := by
  rw [walshMNormSq_congr_ae P p (c • Y)
    (fun z => c * (Y : Ω × (ℝ × ℝ) → ℝ) z)
    (by filter_upwards [Lp.coeFn_smul c Y] with z hz
        rw [hz, Pi.smul_apply, smul_eq_mul]),
    walshMNormSq_eq, ← lintegral_const_mul' (‖c‖ₑ ^ 2) _
      (ENNReal.pow_ne_top enorm_ne_top)]
  refine lintegral_congr fun q => ?_
  rw [show (fun ω => c * (Y : Ω × (ℝ × ℝ) → ℝ) (ω, q)) =
    c • fun ω => (Y : Ω × (ℝ × ℝ) → ℝ) (ω, q) from rfl,
    eLpNorm_const_smul, mul_pow]

private lemma mixed_norm_smul_half {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] (p : ENNReal) (c : ℝ)
    (Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
    walshMNormSq P p (c • Y) ^ (1 / 2 : ℝ) =
      ‖c‖ₑ * walshMNormSq P p Y ^ (1 / 2 : ℝ) := by
  rw [mixed_norm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma mixed_approx_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] (p : ℝ) (hp : 1 ≤ p) (c d : ℝ)
    (X Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
    (A B : ℕ → Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
    (hA : Filter.Tendsto (fun n => walshMNormSq P (ENNReal.ofReal p) (A n - X))
      Filter.atTop (nhds 0))
    (hB : Filter.Tendsto (fun n => walshMNormSq P (ENNReal.ofReal p) (B n - Y))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => walshMNormSq P (ENNReal.ofReal p)
      ((c • A n - d • B n) - (c • X - d • Y))) Filter.atTop (nhds 0) := by
  rw [← tendsto_rpow_half_zero_iff]
  have h1 := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ)
    (tendsto_rpow_half_zero_iff.mpr hA) (Or.inr enorm_ne_top)
  have h2 := ENNReal.Tendsto.const_mul (a := ‖-d‖ₑ)
    (tendsto_rpow_half_zero_iff.mpr hB) (Or.inr enorm_ne_top)
  have hsum := h1.add h2
  simp only [mul_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  rw [show (c • A n - d • B n) - (c • X - d • Y) =
    c • (A n - X) + (-d) • (B n - Y) by
      rw [smul_sub, smul_sub, neg_smul, neg_smul]; abel]
  exact (walshMNormSq_add_rpow_le P p hp _ _).trans_eq
    (by rw [mixed_norm_smul_half, mixed_norm_smul_half])

/-- The squared CDRP temperature-difference seminorm is bounded by the mixed norm of
the difference of mild integrands (`lem:betamoment`, E1, stochastic-integral step). -/
theorem difference_walsh_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (G : (r : ℝ) → 0 ≤ r → MeasurableSpace Ω) (hG : IsNoiseCompatible P W 0 G)
    (J : walshDomain P 0 G →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ : IsWalshIntegral P W 0 G J)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (p β₁ β₂ : ℝ) (hp : 2 ≤ p) (V₁ V₂ : ℝ → ℝ → Lp ℝ 2 P)
    (hV₁ : ∀ r z, 0 ≤ r → HasChaosSeriesSum P I β₁
      (fun k q => rhoK k 0 0 r z q / heat r z) (V₁ r z))
    (hV₂ : ∀ r z, 0 ≤ r → HasChaosSeriesSum P I β₂
      (fun k q => rhoK k 0 0 r z q / heat r z) (V₂ r z))
    (t : ℝ) (ht : 0 < t) :
    ∃ X₁ X₂ : walshDomain P 0 G,
      (∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
        (fun ω => (X₁ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) (ω, q))
          =ᵐ[P] fun ω => (Set.Ioo 0 t).indicator (fun _ => (1 : ℝ)) q.1 *
            (heat (t - q.1) (0 - q.2) * heat q.1 q.2 / heat t 0) *
              (1 + V₁ q.1 q.2 ω)) ∧
      (∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
        (fun ω => (X₂ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) (ω, q))
          =ᵐ[P] fun ω => (Set.Ioo 0 t).indicator (fun _ => (1 : ℝ)) q.1 *
            (heat (t - q.1) (0 - q.2) * heat q.1 q.2 / heat t 0) *
              (1 + V₂ q.1 q.2 ω)) ∧
      eLpNorm (fun ω => V₁ t 0 ω - V₂ t 0 ω) (ENNReal.ofReal p) P ^ 2 ≤
        (ENNReal.ofReal (p - 1) *
          eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p)
            (ProbabilityTheory.gaussianReal 0 1) ^ 2) *
          walshMNormSq P (ENNReal.ofReal p)
            ((β₁ • X₁ - β₂ • X₂ : walshDomain P 0 G) :
              Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) := by
  -- Approximate both mild integrands before taking their linear combination.
  obtain ⟨X₁, hX₁, hJ₁, A₁, hA₁, hconv₁⟩ :=
    exists_normalized_mild_integrand_elementary_approximation P W hW 0 G hG J hJ I hI
      p 0 β₁ hp V₁ (fun r z hr => by simpa only [sub_zero] using hV₁ r z hr.le)
      t 0 ht
  obtain ⟨X₂, hX₂, hJ₂, A₂, hA₂, hconv₂⟩ :=
    exists_normalized_mild_integrand_elementary_approximation P W hW 0 G hG J hJ I hI
      p 0 β₂ hp V₂ (fun r z hr => by simpa only [sub_zero] using hV₂ r z hr.le)
      t 0 ht
  refine ⟨X₁, X₂, ?_, ?_, ?_⟩
  · simpa only [sub_zero] using hX₁
  · simpa only [sub_zero] using hX₂
  · have hconv := mixed_approx_sub P p (by linarith) β₁ β₂
      (X₁ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
      (X₂ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
      A₁ A₂ hconv₁ hconv₂
    have hmem : ∀ n, β₁ • A₁ n - β₂ • A₂ n ∈
        Submodule.span ℝ (walshElementaryIntegrands P 0 G (ENNReal.ofReal p)) := fun n =>
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (hA₁ n))
        (Submodule.smul_mem _ _ (hA₂ n))
    -- The Walsh moment inequality passes to the same approximating difference.
    have hb := eLpNorm_walshIntegral_sq_le_of_tendsto P W hW 0 G hG J hJ p hp
      (β₁ • X₁ - β₂ • X₂) (fun n => β₁ • A₁ n - β₂ • A₂ n) hmem
      (by simpa only [Submodule.coe_sub, Submodule.coe_smul] using hconv)
    rw [J.map_sub, J.map_smul, J.map_smul, hJ₁, hJ₂,
      eLpNorm_congr_ae (Lp.coeFn_sub (V₁ t 0) (V₂ t 0))] at hb
    exact hb

/-- The CDRP temperature-difference seminorm is independent of the spatial endpoint
by the joint shear law (`lem:betamoment`, using `lem:cov:shear`). -/
theorem root_difference_norm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hW : IsWhiteNoise P W) (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (β₁ β₂ p : ℝ) (V₁ V₂ : ℝ → ℝ → Lp ℝ 2 P)
    (hV₁ : ∀ r z, 0 ≤ r → HasChaosSeriesSum P I β₁
      (fun k q => rhoK k 0 0 r z q / heat r z) (V₁ r z))
    (hV₂ : ∀ r z, 0 ≤ r → HasChaosSeriesSum P I β₂
      (fun k q => rhoK k 0 0 r z q / heat r z) (V₂ r z))
    (r z : ℝ) (hr : 0 < r) :
    eLpNorm (fun ω => V₁ r z ω - V₂ r z ω) (ENNReal.ofReal p) P =
      eLpNorm (fun ω => V₁ r 0 ω - V₂ r 0 ω) (ENNReal.ofReal p) P := by
  -- Transport the pair together so that the difference keeps its same-noise law.
  have h := (normalized_chaos_pair_root_identDistrib P W I 0 0 r z
    (fun j : Fin 2 => if j = 0 then β₁ else β₂)
    (fun j : Fin 2 => if j = 0 then V₁ r z else V₂ r z)
    (fun j : Fin 2 => if j = 0 then V₁ r 0 else V₂ r 0)
    hW (fun k _ => hI k) hr
    (fun j => by
      by_cases hj : j = 0
      · simpa only [hj, ↓reduceIte, sub_zero] using hV₁ r z hr.le
      · simpa only [hj, ↓reduceIte, sub_zero] using hV₂ r z hr.le)
    (fun j => by
      by_cases hj : j = 0
      · simpa only [hj, ↓reduceIte, sub_zero] using hV₁ r 0 hr.le
      · simpa only [hj, ↓reduceIte, sub_zero] using hV₂ r 0 hr.le)).2
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simpa only [h10, ↓reduceIte] using h.eLpNorm_eq (ENNReal.ofReal p)

/-- The squared CDRP temperature-difference seminorm at nonnegative times is
measurable (`lem:betamoment`, E1, Volterra preparation). -/
theorem measurable_global_root_difference {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (β₁ β₂ p : ℝ) (hp : 0 < p) (V₁ V₂ : ℝ → ℝ → Lp ℝ 2 P)
    (hV₁ : ∀ r z, 0 ≤ r → HasChaosSeriesSum P I β₁
      (fun k q => rhoK k 0 0 r z q / heat r z) (V₁ r z))
    (hV₂ : ∀ r z, 0 ≤ r → HasChaosSeriesSum P I β₂
      (fun k q => rhoK k 0 0 r z q / heat r z) (V₂ r z)) :
    Measurable (fun r : ℝ => (eLpNorm
      (fun ω => V₁ (max r 0) 0 ω - V₂ (max r 0) 0 ω) (ENNReal.ofReal p) P).toReal ^ 2) := by
  have hm := (measurable_normalized_root_difference_moment P I β₁ β₂ p hp
    (fun r : Set.Ici (0 : ℝ) => V₁ r 0) (fun r : Set.Ici (0 : ℝ) => V₂ r 0)
    (fun r => hV₁ r 0 r.2) (fun r => hV₂ r 0 r.2)).2
  exact hm.comp
    (f := fun r : ℝ => (⟨max r 0, le_max_right r 0⟩ : Set.Ici (0 : ℝ)))
    (measurable_id'.max measurable_const).subtype_mk

/-- Positive CDRP root moments are bounded on a fixed time interval
(`lem:betamoment`, E1, using `eq:momexp`). -/
theorem positive_root_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (β p T : ℝ) (hp : 0 < p) (V : ℝ → ℝ → Lp ℝ 2 P)
    (hV : ∀ r z, 0 ≤ r → HasChaosSeriesSum P I β
      (fun k q => rhoK k 0 0 r z q / heat r z) (V r z)) :
    ∃ B : ℝ, 0 < B ∧ ∀ r ∈ Set.Icc 0 T,
      (∫⁻ ω, ENNReal.ofReal |1 + V r 0 ω| ^ p ∂P) ≤ ENNReal.ofReal B := by
  obtain ⟨C, hC, hbound⟩ := exists_chaos_sum_abs_moment_bound (Ω := Ω) p hp
  refine ⟨C * Real.exp (C * β ^ 4 * T), mul_pos hC (Real.exp_pos _), ?_⟩
  intro r hr
  have hb := hbound P W hW I hI 0 0 r 0 β (V r 0) hr.1
    (by simpa only [sub_zero] using hV r 0 hr.1)
  simp only [sub_zero] at hb
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hr.2 (mul_nonneg hC.le (by positivity)))

/-- A finite positive absolute-moment bound controls the squared real seminorm
(`lem:betamoment`, E1, passage to squared norms). -/
theorem square_norm_le_of_moment_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ℝ) (hp : 0 < p) (f : Ω → ℝ)
    (hf : AEStronglyMeasurable f P) (D : ENNReal) (hD : D ≠ ⊤)
    (hb : (∫⁻ ω, ENNReal.ofReal |f ω| ^ p ∂P) ≤ D) :
    eLpNorm f (ENNReal.ofReal p) P ≠ ⊤ ∧
      (eLpNorm f (ENNReal.ofReal p) P).toReal ^ 2 ≤ D.toReal ^ (2 / p : ℝ) := by
  have hpow : eLpNorm f (ENNReal.ofReal p) P ^ p ≤ D := by
    rw [← lintegral_ofReal_abs_rpow_eq_eLpNorm P hf hp]
    exact hb
  have hfin : eLpNorm f (ENNReal.ofReal p) P ≠ ⊤ :=
    ((ENNReal.rpow_lt_top_iff_of_pos hp).mp (hpow.trans_lt (lt_top_iff_ne_top.mpr hD))).ne
  have h2 := ENNReal.rpow_le_rpow hpow (show 0 ≤ (2 / p : ℝ) by positivity)
  rw [← ENNReal.rpow_mul, show p * (2 / p : ℝ) = 2 by field_simp [hp.ne'],
    ENNReal.rpow_two] at h2
  have ht := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ (2 / p : ℝ)) hD) h2
  rw [ENNReal.toReal_pow, ← ENNReal.toReal_rpow] at ht
  exact ⟨hfin, ht⟩

/-- The squared seminorm of a two-term linear combination is bounded by twice the
sum of its squared seminorms (`lem:betamoment`, E1, mild-integrand decomposition). -/
theorem scaled_add_square {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ℝ) (hp : 1 ≤ p) (f g : Ω → ℝ)
    (hf : eLpNorm f (ENNReal.ofReal p) P ≠ ⊤)
    (hg : eLpNorm g (ENNReal.ofReal p) P ≠ ⊤) (c d : ℝ) :
    eLpNorm (fun ω => c * f ω + d * g ω) (ENNReal.ofReal p) P ^ 2 ≤
      ENNReal.ofReal (2 * (c ^ 2 * (eLpNorm f (ENNReal.ofReal p) P).toReal ^ 2 +
        d ^ 2 * (eLpNorm g (ENNReal.ofReal p) P).toReal ^ 2)) := by
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have htri : eLpNorm (fun ω => c * f ω + d * g ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (|c| * (eLpNorm f (ENNReal.ofReal p) P).toReal +
        |d| * (eLpNorm g (ENNReal.ofReal p) P).toReal) := by
    calc eLpNorm (fun ω => c * f ω + d * g ω) (ENNReal.ofReal p) P
        = eLpNorm (c • f + d • g) (ENNReal.ofReal p) P := rfl
      _ ≤ eLpNorm (c • f) (ENNReal.ofReal p) P +
          eLpNorm (d • g) (ENNReal.ofReal p) P := eLpNorm_add_le hp1
      _ = _ := by
        rw [eLpNorm_const_smul, eLpNorm_const_smul,
          Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (abs_nonneg c), ENNReal.ofReal_mul (abs_nonneg d),
          ENNReal.ofReal_toReal hf, ENNReal.ofReal_toReal hg]
  calc eLpNorm (fun ω => c * f ω + d * g ω) (ENNReal.ofReal p) P ^ 2
      ≤ ENNReal.ofReal (|c| * (eLpNorm f (ENNReal.ofReal p) P).toReal +
        |d| * (eLpNorm g (ENNReal.ofReal p) P).toReal) ^ 2 := by gcongr
    _ = ENNReal.ofReal ((|c| * (eLpNorm f (ENNReal.ofReal p) P).toReal +
        |d| * (eLpNorm g (ENNReal.ofReal p) P).toReal) ^ 2) :=
      (ENNReal.ofReal_pow (by positivity) 2).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hsq := sq_nonneg (|c| * (eLpNorm f (ENNReal.ofReal p) P).toReal -
        |d| * (eLpNorm g (ENNReal.ofReal p) P).toReal)
      nlinarith only [hsq, show (|c| * (eLpNorm f (ENNReal.ofReal p) P).toReal) ^ 2 =
        c ^ 2 * (eLpNorm f (ENNReal.ofReal p) P).toReal ^ 2 by rw [mul_pow, sq_abs],
        show (|d| * (eLpNorm g (ENNReal.ofReal p) P).toReal) ^ 2 =
          d ^ 2 * (eLpNorm g (ENNReal.ofReal p) P).toReal ^ 2 by rw [mul_pow, sq_abs]]

/-- Two finite seminorms control the squared difference seminorm
(`lem:betamoment`, E1, boundedness needed for the Volterra argument). -/
theorem difference_square_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ℝ) (hp : 1 ≤ p) (f g : Ω → ℝ)
    (hf : eLpNorm f (ENNReal.ofReal p) P ≠ ⊤)
    (hg : eLpNorm g (ENNReal.ofReal p) P ≠ ⊤) :
    eLpNorm (fun ω => f ω - g ω) (ENNReal.ofReal p) P ≠ ⊤ ∧
      (eLpNorm (fun ω => f ω - g ω) (ENNReal.ofReal p) P).toReal ^ 2 ≤
        2 * ((eLpNorm f (ENNReal.ofReal p) P).toReal ^ 2 +
          (eLpNorm g (ENNReal.ofReal p) P).toReal ^ 2) := by
  have heq : (fun ω => f ω - g ω) = fun ω => (1 : ℝ) * f ω + (-1 : ℝ) * g ω := by
    funext ω
    ring
  have hb := scaled_add_square P p hp f g hf hg 1 (-1)
  rw [← heq] at hb
  norm_num only [one_pow, neg_one_sq, one_mul] at hb
  have hfin : eLpNorm (fun ω => f ω - g ω) (ENNReal.ofReal p) P ≠ ⊤ := by
    have htop := hb.trans_lt ENNReal.ofReal_lt_top
    intro h
    simp only [h, ENNReal.top_pow (by norm_num : (2 : ℕ) ≠ 0), lt_self_iff_false] at htop
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at ht
  exact ⟨hfin, ht⟩
end GreensCDRP.Chaos.TemperatureMoment

end
