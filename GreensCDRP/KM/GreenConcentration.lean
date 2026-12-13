module

public import GreensCDRP.KM.GreenConcentrationAux
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-! # Deterministic Green rate and time-slab concentration

Proof providers. Source labels: women
and lm:Z-grid of the KPZ resubmission, pin SHA-256
48e06978df2a1443039e5c79f1173d34ca79ca68ba763907daafe39afadb9426.
The author ruling of 2026-12-11, B (one-point terms), authorizes route B,
steps 1 and 2, with the referee repairs. These are general temperature-one
Green-field statements. No moment or concentration input is assumed.

Means are literal relations containing positivity and integrability, rather
than total real-valued functions with unspecified values. The deterministic
rate theorem supplies the mean function and its finite supremum together.
The slab estimate uses the physical Green function and k = ceil(t-s), and
centres at its expectation. The separate recentering helper uses only the
Fekete rate, bounded-window moments and the logarithmic heat prefactor.
The order in laneB-repairs items 4 and 5 is unknown-centred Green shape,
then stationary calibration, then substitution into the sharp statements.
The unknown-centred helpers follow lm:Z-grid and thm:Z-cont with the mean
rate as a parameter and CGH p.locreg for the spatial comparison; they are
proof-time helpers outside this draft. Frozen sharp statements are unchanged.
No statement erratum or open source question applies to these new lemmas.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace GreensCDRP

/-- `m(d) = E log R(d,0 | 0,0)`, route B for `lm:Z-grid`:
the literal mean relation at positive duration, with positivity and integrability. -/
def normalized_green_mean_value
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : NormalizedGreenField Ω) (d : Set.Ioi (0 : ℝ)) (m : ℝ) : Prop :=
  (∀ᵐ ω ∂P, 0 < normalizedGreen (Z ω) 1 0 0 d 0 d.2.le) ∧
    Integrable (fun ω => Real.log (normalizedGreen (Z ω) 1 0 0 d 0 d.2.le)) P ∧
    m = ∫ ω, Real.log (normalizedGreen (Z ω) 1 0 0 d 0 d.2.le) ∂P

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : NormalizedGreenField Ω) (d : Set.Ioi (0 : ℝ)) (m : ℝ) :
    normalized_green_mean_value P Z d m ↔
      (∀ᵐ ω ∂P, 0 < normalizedGreen (Z ω) 1 0 0 d 0 d.2.le) ∧
      Integrable (fun ω => Real.log (normalizedGreen (Z ω) 1 0 0 d 0 d.2.le)) P ∧
      m = ∫ ω, Real.log (normalizedGreen (Z ω) 1 0 0 d 0 d.2.le) ∂P := Iff.rfl

/-- `E L` with `L = log Z(t,y | s,x)`, route B for `lm:Z-grid`:
the physical Green log mean on the strict endpoint domain. -/
def green_log_mean_value
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : NormalizedGreenField Ω) (p : ↥strictTimeOrderedQuadruples) (m : ℝ) : Prop :=
  (∀ᵐ ω ∂P, 0 < greenFunction (Z ω) 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) ∧
    Integrable (fun ω => Real.log
      (greenFunction (Z ω) 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)) P ∧
    m = ∫ ω, Real.log
      (greenFunction (Z ω) 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) ∂P

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : NormalizedGreenField Ω) (p : ↥strictTimeOrderedQuadruples) (m : ℝ) :
    green_log_mean_value P Z p m ↔
      (∀ᵐ ω ∂P, 0 < greenFunction (Z ω) 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) ∧
      Integrable (fun ω => Real.log
        (greenFunction (Z ω) 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)) P ∧
      m = ∫ ω, Real.log
        (greenFunction (Z ω) 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) ∂P := Iff.rfl

-- women, lm:Z-grid: route B, step 1
/-- Bridge Jensen and the deterministic rate for `lm:Z-grid`: the finite
normalized mean is superadditive, and its rate tends to its finite supremum.
The real-time limit is through positive durations. Normalize the heat-bridge
density before log Jensen; positive and inverse bounded-window moments justify
Fubini and bound the mean below uniformly as the remainder duration tends to
zero. Together with the annealed upper bound this gives real-time Fekete
convergence. The rate is supplied by IsLUB and the limit, with no hypothesis
about its value. LaneB-repairs items 4 and 5 place this unknown rate before
the unknown-centred lm:Z-grid / thm:Z-cont helpers, whose spatial step uses
CGH p.locreg; stationary calibration and sharp substitution come afterwards. -/
theorem normalized_green_mean_rate_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∃ m : Set.Ioi (0 : ℝ) → ℝ,
      (∀ d, normalized_green_mean_value P Z d (m d)) ∧
      (∀ a b : Set.Ioi (0 : ℝ),
        m a + m b ≤ m ⟨a.1 + b.1, add_pos a.2 b.2⟩) ∧
      ∃ a₀ : ℝ,
        IsLUB (Set.range (fun d : Set.Ioi (0 : ℝ) => m d / d.1)) a₀ ∧
        m ⟨1, zero_lt_one⟩ ≤ a₀ ∧ a₀ ≤ 0 ∧
        Tendsto (fun d : Set.Ioi (0 : ℝ) => m d / d.1)
          (Filter.comap Subtype.val atTop) (𝓝 a₀) := by
  let m : Set.Ioi (0 : ℝ) → ℝ := fun d =>
    ∫ ω, Real.log (normalizedGreen (Z ω) 1 0 0 d 0 d.2.le) ∂P
  have hm (d : Set.Ioi (0 : ℝ)) : normalized_green_mean_value P Z d (m d) := by
    refine ⟨?_, isRnField_integrable_log P W hW Z hZ 0 0 d 0 1 d.2, rfl⟩
    exact (isRnField_ae_positive Ω P W hW Z hZ).mono fun _ h => h 0 0 d 0 1 d.2.le
  -- Normalize the heat bridge before applying log Jensen and Fubini.
  have hs (a b : Set.Ioi (0 : ℝ)) :
      m a + m b ≤ m ⟨a.1 + b.1, add_pos a.2 b.2⟩ :=
    (isRnField_log_mean_superadditive P W hW Z hZ a b a.2 b.2).2.2.2
  -- The annealed upper bound and inverse moments control every bounded remainder.
  have hu (d : Set.Ioi (0 : ℝ)) : m d ≤ 0 := by
    obtain ⟨K, _, hb⟩ := isRnField_log_mean_window_bounds P W hW Z hZ d
    exact (hb d le_rfl).2.2
  have hb (H : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ d : Set.Ioi (0 : ℝ), d.1 ≤ H → -K ≤ m d := by
    obtain ⟨K, hK, hbound⟩ := isRnField_log_mean_window_bounds P W hW Z hZ H
    exact ⟨K, hK, fun d hd => (hbound d hd).2.1⟩
  -- The real-time fixed-block Fekete argument supplies the finite supremum and limit.
  exact ⟨m, hm, hs, green_mean_fekete m hs hu hb⟩

/-- Restoring the deterministic heat prefactor gives the physical mean,
with positivity and integrability; lane B recentering for `lm:Z-grid`. -/
theorem green_log_mean_value_of_normalized {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : NormalizedGreenField Ω)
    (d : Set.Ioi (0 : ℝ)) (m : ℝ) (hm : normalized_green_mean_value P Z d m) :
    green_log_mean_value P Z ⟨(0, 0, d.1, 0), d.2⟩ (m + Real.log (heat d.1 0)) := by
  have hk := HeatKernel.heat_pos d.2 0
  have he : (fun ω => Real.log (greenFunction (Z ω) 1 0 0 d.1 0 d.2)) =ᵐ[P]
      fun ω => Real.log (heat d.1 0) +
        Real.log (normalizedGreen (Z ω) 1 0 0 d.1 0 d.2.le) := by
    filter_upwards [hm.1] with ω hω
    simp only [greenFunction, sub_zero, Real.log_mul hk.ne' hω.ne']
  refine ⟨?_, ((integrable_const _).add hm.2.1).congr he.symm, ?_⟩
  · filter_upwards [hm.1] with ω hω
    simpa only [greenFunction, sub_zero] using mul_pos hk hω
  · rw [integral_congr_ae he, integral_add (integrable_const _) hm.2.1,
      integral_const, probReal_univ, one_smul, ← hm.2.2]
    exact add_comm _ _

/-- The zero-displacement heat correction is logarithmic in duration;
lane B recentering for `lm:Z-grid`. -/
theorem log_heat_zero {d : ℝ} (hd : 0 < d) :
    Real.log (heat d 0) = -(Real.log (2 * Real.pi) + Real.log d) / 2 := by
  rw [HeatKernel.heat_eq_of_pos hd]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div,
    Real.exp_zero, mul_one, Real.log_inv]
  rw [Real.log_sqrt (by positivity), Real.log_mul (by positivity) hd.ne']
  ring

/-- The heat correction is uniformly sublinear in the duration window
with a fixed positive lower cutoff; lane B recentering for `lm:Z-grid`. -/
theorem heat_log_window_recentering (ε C d_star : ℝ)
    (hε : 0 < ε) (hC : 0 < C) (hd_star : 0 < d_star) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : Set.Ioi (0 : ℝ),
      d_star ≤ d.1 → d.1 ≤ 2 * C * (n : ℝ) →
        |Real.log (heat d.1 0)| ≤ ε * (n : ℝ) := by
  let L := |Real.log (2 * Real.pi)| + |Real.log d_star| + |Real.log (2 * C)|
  have ht : Tendsto (fun x : ℝ => (L + Real.log x) / x) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h
    simpa only [add_div, add_zero, id_eq] using (tendsto_const_nhds.div_atTop tendsto_id).add h
  have hev := (tendsto_order.mp ht).2 ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max 1 N)
  refine ⟨n₀, ?_⟩
  intro n hn d hdl hdu
  have hn' : max 1 N ≤ (n : ℝ) := hn₀.trans (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hn'
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hnlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hloglo := Real.log_le_log hd_star hdl
  have hloghi : Real.log d.1 ≤ Real.log (2 * C) + Real.log (n : ℝ) := by
    rw [← Real.log_mul (mul_pos two_pos hC).ne' hnpos.ne']
    exact Real.log_le_log d.2 hdu
  have hlogabs : |Real.log d.1| ≤ |Real.log d_star| + |Real.log (2 * C)| + Real.log (n : ℝ) := by
    apply abs_le.mpr
    constructor
    · linarith only [hloglo, neg_abs_le (Real.log d_star), abs_nonneg (Real.log (2 * C)), hnlog]
    · linarith only [hloghi, le_abs_self (Real.log (2 * C)), abs_nonneg (Real.log d_star)]
  have hbound : |Real.log (heat d.1 0)| ≤ L + Real.log (n : ℝ) := by
    rw [log_heat_zero d.2, abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 2 from two_pos)]
    have hsum := abs_add_le (Real.log (2 * Real.pi)) (Real.log d.1)
    dsimp only [L]
    linarith only [hsum, hlogabs, abs_nonneg (Real.log (2 * Real.pi)),
      abs_nonneg (Real.log d_star), abs_nonneg (Real.log (2 * C)), hnlog]
  exact hbound.trans ((div_lt_iff₀ hnpos).mp (hN n ((le_max_right _ _).trans hn'))).le

-- lm:Z-grid: laneB-repairs item 5, recentering before unknown-centred shape
/-- Uniform recentering for the lm:Z-grid duration window: for each positive
epsilon, C and d_star, the physical log mean differs from a₀ d by at most
epsilon n/4 for all sufficiently large n and all d in [d_star, 2 C n].
The witnesses m and a₀ satisfy the same literal mean, IsLUB and limit
relations as normalized_green_mean_rate; uniqueness identifies their rate
with that theorem's rate. They are chosen before all window parameters.

LaneB-repairs item 5 proves this from Fekete convergence m(d)/d to a₀ above
a fixed large duration and positive and inverse bounded-window moment bounds
below it. The lower cutoff d_star makes the physical heat correction
-(1/2) log(2 pi d) uniformly O(log n) on the full window. Allocate the error
budget between these terms to obtain epsilon n/4. Integrability of the
physical log mean is included in green_log_mean_value, as a conclusion.

This helper and concentration at E L feed the paper's unknown-centred
lm:Z-grid / thm:Z-cont proof-time helpers, using CGH p.locreg for space.
Those helpers do not use the value of a₀. Stationary identification precedes
substitution into the sharp one-point lemmas and unchanged frozen statements.
No mean bound, limit or rate value is a hypothesis about the noise. -/
theorem green_log_mean_recentering_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∃ m : Set.Ioi (0 : ℝ) → ℝ,
      (∀ d, normalized_green_mean_value P Z d (m d)) ∧
      ∃ a₀ : ℝ,
        IsLUB (Set.range (fun d : Set.Ioi (0 : ℝ) => m d / d.1)) a₀ ∧
        Tendsto (fun d : Set.Ioi (0 : ℝ) => m d / d.1)
          (Filter.comap Subtype.val atTop) (𝓝 a₀) ∧
        ∀ (ε C d_star : ℝ), 0 < ε → 0 < C → 0 < d_star →
          ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
            ∀ d : Set.Ioi (0 : ℝ), d_star ≤ d.1 → d.1 ≤ 2 * C * (n : ℝ) →
              ∃ l : ℝ, green_log_mean_value P Z ⟨(0, 0, d.1, 0), d.2⟩ l ∧
                |l - a₀ * d.1| ≤ ε * (n : ℝ) / 4 := by
  obtain ⟨m, hm, _, a₀, hlub, _, _, hlim⟩ := normalized_green_mean_rate_provider P W hW Z hZ
  refine ⟨m, hm, a₀, hlub, hlim, ?_⟩
  intro ε C d_star hε hC hd_star
  have hu (d : Set.Ioi (0 : ℝ)) : m d ≤ 0 := by
    obtain ⟨K, _, hbound⟩ := isRnField_log_mean_window_bounds P W hW Z hZ d
    rw [(hm d).2.2]
    exact (hbound d le_rfl).2.2
  have hb (H : ℝ) : ∃ K : ℝ, ∀ d : Set.Ioi (0 : ℝ), d.1 ≤ H → -K ≤ m d := by
    obtain ⟨K, _, hbound⟩ := isRnField_log_mean_window_bounds P W hW Z hZ H
    refine ⟨K, fun d hd => ?_⟩
    rw [(hm d).2.2]
    exact (hbound d hd).2.1
  -- Allocate half the error to the mean and half to the heat correction.
  obtain ⟨n₁, hn₁⟩ := green_mean_window_recentering m a₀ hlim hu hb (ε / 8) C
    (div_pos hε (by norm_num)) hC
  obtain ⟨n₂, hn₂⟩ := heat_log_window_recentering (ε / 8) C d_star
    (div_pos hε (by norm_num)) hC hd_star
  refine ⟨max n₁ n₂, ?_⟩
  intro n hn d hdl hdu
  refine ⟨m d + Real.log (heat d.1 0), green_log_mean_value_of_normalized P Z d (m d) (hm d), ?_⟩
  have h₁ := hn₁ n ((le_max_left _ _).trans hn) d hdu
  have h₂ := hn₂ n ((le_max_right _ _).trans hn) d hdl hdu
  calc
    |m d + Real.log (heat d.1 0) - a₀ * d.1| =
        |(m d - a₀ * d.1) + Real.log (heat d.1 0)| := congrArg abs (by ring)
    _ ≤ |m d - a₀ * d.1| + |Real.log (heat d.1 0)| := abs_add_le _ _
    _ ≤ ε * (n : ℝ) / 4 := by linarith only [h₁, h₂]

/-- Short-slab normalized log kernels have a uniform exponential moment;
the one-slab input to heat replacement in `lm:Z-grid`, route B. -/
theorem isRnField_short_slab_log_exponential_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s y t x : ℝ) (hst : s < t), t - s ≤ 1 →
      Integrable (fun ω => Real.exp |Real.log
        (normalizedGreen (Z ω) 1 s y t x hst.le)|) P ∧
      (∫ ω, Real.exp |Real.log (normalizedGreen (Z ω) 1 s y t x hst.le)| ∂P) ≤ K := by
  obtain ⟨A, hA, hb⟩ := isRnField_negative_root_moment_exponential 1 one_pos
  refine ⟨1 + A * Real.exp A, by positivity, ?_⟩
  intro s y t x hst hshort
  have hd := (isRnField_eval_root_identDistrib P W hW Z hZ s y t x 1 hst).comp measurable_id.inv
  dsimp only [Function.comp_def, id_eq] at hd
  obtain ⟨hir, hbr⟩ := hb Ω P W hW Z hZ (t - s) (sub_pos.mpr hst).le
  simp only [Real.rpow_neg_one] at hir hbr
  have hinv : Integrable (fun ω => (normalizedGreen (Z ω) 1 s y t x hst.le)⁻¹) P :=
    hd.symm.integrable_snd hir
  have hbound : (∫ ω, (normalizedGreen (Z ω) 1 s y t x hst.le)⁻¹ ∂P) ≤ A * Real.exp A := by
    refine hd.integral_eq.trans_le (hbr.trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hshort hA.le)) hA.le
  have hp := (isRnField_ae_positive Ω P W hW Z hZ).mono fun _ h => h s y t x 1 hst.le
  obtain ⟨hi, he⟩ := isRnField_integrable_and_integral_eq_one P W hW Z hZ s y t x 1 hst
  dsimp only [normalizedGreen] at hinv hbound ⊢
  have hexp := integrable_exp_abs_log_of_integrable_inv P _ hp hi hinv
  refine ⟨hexp, ?_⟩
  have hmono := integral_mono_ae hexp (hi.add hinv)
    (hp.mono fun _ h => exp_abs_log_le_self_add_inv h)
  change (∫ ω, Real.exp |Real.log (Z ω (⟨(s, y, t, x), hst.le⟩, 1))| ∂P) ≤
    (∫ ω, Z ω (⟨(s, y, t, x), hst.le⟩, 1) +
      (Z ω (⟨(s, y, t, x), hst.le⟩, 1))⁻¹ ∂P) at hmono
  rw [integral_add hi hinv, he] at hmono
  exact hmono.trans (add_le_add le_rfl hbound)

/-- When there is one slab, heat replacement leaves its deterministic
heat kernel and the log error is the normalized log; `lm:Z-grid`, route B. -/
theorem green_heat_replacement_one_slab {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s y t x : ℝ) (hst : s < t), t - s ≤ 1 →
      0 < heat (t - s) (x - y) ∧
      Integrable (fun ω => Real.exp |Real.log (greenFunction (Z ω) 1 s y t x hst) -
        Real.log (heat (t - s) (x - y))|) P ∧
      (∫ ω, Real.exp |Real.log (greenFunction (Z ω) 1 s y t x hst) -
        Real.log (heat (t - s) (x - y))| ∂P) ≤ K := by
  obtain ⟨K, hK, hbound⟩ := isRnField_short_slab_log_exponential_moment P W hW Z hZ
  refine ⟨K, hK, ?_⟩
  intro s y t x hst hshort
  have hk := HeatKernel.heat_pos (sub_pos.mpr hst) (x - y)
  obtain ⟨hi, hb⟩ := hbound s y t x hst hshort
  have he : (fun ω => Real.exp |Real.log (greenFunction (Z ω) 1 s y t x hst) -
      Real.log (heat (t - s) (x - y))|) =ᵐ[P]
      fun ω => Real.exp |Real.log (normalizedGreen (Z ω) 1 s y t x hst.le)| := by
    filter_upwards [isRnField_ae_positive Ω P W hW Z hZ] with ω hp
    have hω : 0 < normalizedGreen (Z ω) 1 s y t x hst.le := hp s y t x 1 hst.le
    rw [greenFunction, Real.log_mul hk.ne' hω.ne', add_sub_cancel_left]
  refine ⟨hk, hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact hb

end GreensCDRP

end
