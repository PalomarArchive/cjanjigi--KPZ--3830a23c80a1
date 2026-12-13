module

public import KPZHorizon.Zhang.ModelIBPAux
public import GaussianAnalysis.Exponential.OneJumpLocalization
public import GaussianAnalysis.Exponential.CylindricalSobolev
public import GaussianAnalysis.Isonormal.BrownianIntervals
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-!
# Brownian interval tests and smooth compact loadings

Deterministic integration by parts identifies the mollified noise with the
Brownian interval isometry; Z, `eq:mollification`, pinned ZH-E6 §7.2.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open GaussianAnalysis.OneJumpLocalization
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

/-- The isometric inclusion of one spatial noise coordinate into the two-line
noise space; Z, `lem:Gaussian-IBP`, pinned ZH-E6 §7.2. -/
noncomputable def noiseSingleLinearIsometry (i : Fin 2) :
    Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] OneLevelNoise where
  toFun := fun f => PiLp.single 2 i f
  map_add' f g := PiLp.single_add (β := fun _ : Fin 2 => Lp ℝ 2 (volume : Measure ℝ)) 2 i (a := f) (b := g)
  map_smul' c f := by
    apply PiLp.ext
    intro j
    simp only [PiLp.single_apply, PiLp.smul_apply, RingHom.id_apply]
    by_cases hj : j = i <;> simp only [hj, ite_true, ite_false, smul_zero]
  norm_map' f := PiLp.norm_single 2 (fun _ : Fin 2 => Lp ℝ 2 (volume : Measure ℝ)) i f

/-- The oriented interval is jointly measurable in its endpoint and spatial
variable; Z, `eq:mollification`, pinned ZH-E6 §7.2. -/
theorem measurable_orientedInterval :
    Measurable (fun p : ℝ × ℝ => orientedInterval p.1 p.2) :=
  GaussianAnalysis.measurable_orientedInterval

/-- Oriented interval indicators have absolute value at most one;
Z, `eq:mollification`, pinned ZH-E6 §7.2. -/
theorem abs_orientedInterval_le_one (z y : ℝ) : |orientedInterval z y| ≤ 1 := by
  by_cases hy : 0 < y
  · by_cases hz : y ≤ z <;> simp [orientedInterval, mem_Ioc, hy, hz, not_le.mpr hy]
  · by_cases hz : z < y <;> simp [orientedInterval, mem_Ioc, hy, hz, le_of_not_gt hy]

/-- Integration of a compactly supported derivative against an oriented
interval gives its negative value; Z, `eq:mollification`, pinned ZH-E6 §7.2. -/
theorem integral_deriv_orientedInterval {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (y : ℝ) :
    Integrable (fun z => deriv g z * orientedInterval z y) ∧
      (∫ z, deriv g z * orientedInterval z y) = -g y := by
  have hdi : Integrable (deriv g) :=
    (hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  refine ⟨hdi.mul_bdd (GaussianAnalysis.measurable_orientedInterval.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using abs_orientedInterval_le_one z y), ?_⟩
  by_cases hy : 0 < y
  · have he : (fun z => deriv g z * orientedInterval z y) = (Ici y).indicator (deriv g) := by
      funext z
      by_cases hz : y ≤ z <;> simp [orientedInterval, mem_Ioc, hy, not_le.mpr hy, hz]
    rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    exact hc.integral_Ioi_deriv_eq hg y
  · have he : (fun z => deriv g z * orientedInterval z y) = (Iio y).indicator (fun z => -deriv g z) := by
      funext z
      by_cases hz : z < y <;> simp [orientedInterval, mem_Ioc, hy, le_of_not_gt hy, hz]
    rw [he, integral_indicator measurableSet_Iio, integral_neg,
      ← integral_Iic_eq_integral_Iio, hc.integral_Iic_deriv_eq hg]

/-- A compact smooth test is minus the integral of its derivative against
the Brownian interval tests; Z, `eq:mollification`, pinned ZH-E6 §7.2. -/
theorem integral_deriv_smul_intervalTest {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) :
    Integrable (fun z => deriv g z • orientedIntervalTest z) ∧
      (∫ z, deriv g z • orientedIntervalTest z) =
        -(hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).toLp g := by
  have hdi : Integrable (deriv g) :=
    (hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  have hi : Integrable (fun z => deriv g z • orientedIntervalTest z) :=
    ((hg.continuous_deriv le_rfl).smul
      GaussianAnalysis.continuous_orientedIntervalTest).integrable_of_hasCompactSupport hc.deriv.smul_right
  refine ⟨hi, ?_⟩
  apply (innerSL_inj (𝕜 := ℝ)).mp
  apply ContinuousLinearMap.ext_on dense_span_orientedIntervalTest_provider
  rintro _ ⟨a, rfl⟩
  have hja : Integrable (orientedInterval a) := by
    have h (u v : ℝ) : MemLp ((Ioc u v).indicator (fun _ : ℝ => (1 : ℝ))) 1 volume :=
      memLp_indicator_const 1 measurableSet_Ioc 1 (Or.inr measure_Ioc_lt_top.ne)
    exact memLp_one_iff_integrable.mp ((h 0 a).sub (h a 0))
  -- Absolute product integrability is established before signed Fubini.
  have hp : Integrable (fun p : ℝ × ℝ => deriv g p.1 * orientedInterval p.1 p.2 * orientedInterval a p.2) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => orientedInterval p.1 p.2)
        (volume.prod volume) := GaussianAnalysis.measurable_orientedInterval.aestronglyMeasurable
    have hb := (hdi.mul_prod hja).bdd_mul hm
      (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using abs_orientedInterval_le_one p.1 p.2)
    apply hb.congr
    exact Eventually.of_forall fun p => by dsimp only [Function.uncurry]; ring
  have hinner (z : ℝ) : inner ℝ (orientedIntervalTest z) (orientedIntervalTest a) =
      ∫ y, orientedInterval z y * orientedInterval a y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(orientedIntervalTest_properties_provider z z).1,
      (orientedIntervalTest_properties_provider a a).1] with y hz ha
    simp only [hz, ha, Real.inner_apply]
  change inner ℝ (∫ z, deriv g z • orientedIntervalTest z) (orientedIntervalTest a) = _
  calc
    _ = ∫ z, deriv g z * inner ℝ (orientedIntervalTest z) (orientedIntervalTest a) := by
      rw [real_inner_comm (orientedIntervalTest a) (∫ z, deriv g z • orientedIntervalTest z),
        ← integral_inner hi]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only
        rw [inner_smul_right, real_inner_comm (orientedIntervalTest z) (orientedIntervalTest a)]
    _ = ∫ z, ∫ y, deriv g z * orientedInterval z y * orientedInterval a y := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only
        rw [hinner, ← integral_const_mul]
        congr 1
        funext y
        ring
    _ = ∫ y, ∫ z, deriv g z * orientedInterval z y * orientedInterval a y := integral_integral_swap hp
    _ = ∫ y, -g y * orientedInterval a y := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only
        rw [integral_mul_const, (integral_deriv_orientedInterval hg hc y).2]
    _ = _ := by
      change _ = inner ℝ (-((hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).toLp g))
        (orientedIntervalTest a)
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_neg ((hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).toLp g),
        (hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).coeFn_toLp,
        (orientedIntervalTest_properties_provider a a).1] with y hn hg0 ha
      simp only [hn, hg0, ha, Pi.neg_apply, Real.inner_apply]

/-- The Brownian interval isometry evaluates a compact smooth test by ordinary
integration by parts; Z, `eq:mollification`, pinned ZH-E6 §7.2. -/
theorem brownian_isometry_compact_test {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ)) (hB : Measurable B)
    (T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 P)
    (hT : ∀ z, (T (orientedIntervalTest z) : Ω → ℝ) =ᵐ[P] fun sample => B sample z)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (T ((hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).toLp g) : Ω → ℝ) =ᵐ[P]
      fun sample => -∫ z, deriv g z * B sample z := by
  have heval : Continuous (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2) := continuous_fst.eval continuous_snd
  have hr : StronglyMeasurable (fun p : ℝ × Ω => deriv g p.1 * B p.2 p.1) :=
    (((hg.continuous_deriv le_rfl).measurable.comp measurable_fst).mul
      (heval.measurable.comp ((hB.comp measurable_snd).prodMk measurable_fst))).stronglyMeasurable
  have hsection : ∀ᵐ z ∂volume, (fun sample => deriv g z * B sample z) =ᵐ[P]
      (T (deriv g z • orientedIntervalTest z) : Ω → ℝ) := by
    apply Eventually.of_forall
    intro z
    rw [map_smul]
    filter_upwards [hT z, Lp.coeFn_smul (deriv g z) (T (orientedIntervalTest z))] with sample hz hs
    rw [hs, Pi.smul_apply, smul_eq_mul, hz]
  have hid := integral_deriv_smul_intervalTest hg hc
  obtain ⟨_, _, _, _, he⟩ := integral_parameterized_image_ae_provider volume P T
    (fun z => deriv g z • orientedIntervalTest z) hid.1
    (fun p => deriv g p.1 * B p.2 p.1) hr hsection
  rw [hid.2, map_neg] at he
  filter_upwards [he, Lp.coeFn_neg (T ((hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).toLp g))]
    with sample hs hn
  rw [hn, Pi.neg_apply] at hs
  linarith only [hs]

/-- The slope test of the Brownian isometry is the existing pathwise noise;
Z, `eq:mollification`, pinned ZH-E6 §7.2. -/
theorem brownian_isometry_slope {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 P) (i : Fin 2)
    (hT : ∀ z, (T (orientedIntervalTest z) : Model β φ.toFun → ℝ) =ᵐ[P] fun M => M.val i z)
    (ε : PositiveReal) (t : ℝ) :
    (T (φ.slopeTest ε t) : Model β φ.toFun → ℝ) =ᵐ[P] fun M => noise M ε i t := by
  let g (z : ℝ) := φ.rescale ε (t - z)
  have hp := φ.rescale_properties_provider ε
  have hg : ContDiff ℝ 1 g := (hp.1.comp (contDiff_const.sub contDiff_id)).of_le (by simp)
  have hker : HasCompactSupport (φ.rescale ε) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hp.2.2.2.1
  have hc : HasCompactSupport g := hker.comp_homeomorph (Homeomorph.subLeft t)
  have hder (z : ℝ) : deriv g z = -((ε.val⁻¹) ^ 2 * deriv φ.toFun ((t - z) / ε.val)) := by
    have hd := ((φ.smooth.differentiable (by simp)).differentiableAt.hasDerivAt.comp z
      (((hasDerivAt_id z).const_sub t).div_const ε.val)).const_mul ε.val⁻¹
    have hd' : HasDerivAt g (ε.val⁻¹ * (deriv φ.toFun ((t - z) / ε.val) * (-1 / ε.val))) z := by
      simpa only [g, RealMollifier.rescale, Function.comp_def, id_eq] using hd
    rw [hd'.deriv]
    simp only [div_eq_mul_inv]
    ring
  have htest : (hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).toLp g = φ.slopeTest ε t := by
    apply Lp.ext
    exact (hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).coeFn_toLp.trans
      (φ.tests_coeFn_provider ε t).1.symm
  have he := brownian_isometry_compact_test P (fun M => originalPath M i)
    (measurable_originalPath i) T hT g hg hc
  rw [htest] at he
  filter_upwards [he] with M hM
  rw [hM]
  change -(∫ z, deriv g z * M.val i z) = ∫ z, slopeIntegrand φ.toFun ε M.val i t z
  simp_rw [hder, neg_mul, integral_neg, neg_neg]
  rfl

/-- The interval test of the Brownian isometry is the pinned pathwise
convolution; Z, `eq:mollification`, pinned ZH-E6 §7.2. -/
theorem brownian_isometry_interval {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 P) (i : Fin 2)
    (hT : ∀ z, (T (orientedIntervalTest z) : Model β φ.toFun → ℝ) =ᵐ[P] fun M => M.val i z)
    (ε : PositiveReal) (t : ℝ) :
    (T (φ.intervalTest ε t) : Model β φ.toFun → ℝ) =ᵐ[P]
      fun M => environment M ⟨ε.val, ε.property.le⟩ i t := by
  let g := φ.intervalFunction ε t
  have hp := φ.intervalFunction_properties_provider ε t
  have hg : ContDiff ℝ 1 g := hp.1.of_le (by simp)
  have hc : HasCompactSupport g := isCompact_Icc.of_isClosed_subset isClosed_closure hp.2.1
  have htest : (hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).toLp g = φ.intervalTest ε t := by
    apply Lp.ext
    exact (hg.continuous.memLp_of_hasCompactSupport hc (p := 2)).coeFn_toLp.trans
      (φ.tests_coeFn_provider ε t).2.symm
  have he := brownian_isometry_compact_test P (fun M => originalPath M i)
    (measurable_originalPath i) T hT g hg hc
  rw [htest] at he
  filter_upwards [he] with M hM
  rw [hM]
  change -(∫ z, deriv g z * M.val i z) = environment M (⟨ε.val, ε.property.le⟩ : ℝ≥0) i t
  have hk := φ.rescale_properties_provider ε
  have heven : ∀ r, φ.rescale ε (-r) = φ.rescale ε r := hk.2.1
  have hkc : HasCompactSupport (φ.rescale ε) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hk.2.2.2.1
  have hi₀ : Integrable (fun z => φ.rescale ε z * M.val i z) :=
    (hk.1.continuous.mul (M.property.1 i)).integrable_of_hasCompactSupport hkc.mul_right
  have hi₁ : Integrable (fun z => φ.rescale ε (z - t) * M.val i z) :=
    ((hk.1.continuous.comp (continuous_id.sub continuous_const)).mul (M.property.1 i)).integrable_of_hasCompactSupport
      (hkc.comp_homeomorph (Homeomorph.subRight t)).mul_right
  have hder : deriv g = fun z => φ.rescale ε z - φ.rescale ε (z - t) :=
    funext fun z => (hp.2.2.2 z).deriv
  have hiA : Integrable (fun r => φ.rescale ε r * M.val i (t - r)) := by
    have h := hi₁.comp_sub_left t
    simpa only [sub_sub_cancel_left, heven] using h
  have hiB : Integrable (fun r => φ.rescale ε r * M.val i (-r)) := by
    have h := hi₀.comp_neg
    simpa only [heven] using h
  have hA : (∫ r, φ.rescale ε r * M.val i (t - r)) =
      ∫ z, φ.rescale ε (z - t) * M.val i z := by
    have h := integral_sub_left_eq_self (fun z => φ.rescale ε (z - t) * M.val i z) volume t
    simpa only [sub_sub_cancel_left, heven] using h
  have hB : (∫ r, φ.rescale ε r * M.val i (-r)) = ∫ z, φ.rescale ε z * M.val i z := by
    have h := integral_neg_eq_self (fun z => φ.rescale ε z * M.val i z) volume
    simpa only [heven] using h
  rw [hder]
  simp_rw [sub_mul]
  rw [integral_sub hi₀ hi₁]
  have henv : environment M ⟨ε.val, ε.property.le⟩ i t =
      ∫ r, φ.rescale ε r * (M.val i (t - r) - M.val i (-r)) := by
    simp only [environment, ε.property.ne', ↓reduceDIte, mollifiedEnvironment,
      smoothingIntegrand, RealMollifier.rescale]
  rw [henv]
  simp_rw [mul_sub]
  rw [integral_sub hiA hiB, hA, hB]
  ring

/-- Multiplication by a deterministic constant preserves the Gaussian Sobolev
graph; pinned ZH-E6 §7.5, (15)–(17). -/
theorem sobolev_const_mul {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    {f : Ω → ℝ} {D : Ω → H} (hf : GaussianSobolev.has_malliavin_derivative P W f D) (c : ℝ) :
    GaussianSobolev.has_malliavin_derivative P W (fun s => c * f s) (fun s => c • D s) := by
  have ht := GaussianSobolev.has_derivative_linear P W hW (fun _ : Fin 1 => f)
    (fun _ => D) (fun _ => hf) (c • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ))
  simpa only [smul_apply, ContinuousLinearMap.proj_apply,
    Fin.sum_univ_one, Pi.single_eq_same, smul_eq_mul, mul_one] using ht

/-- An integrable exponential family has the displayed logarithmic Gaussian
derivative, with a deterministic loading bound; pinned ZH-E6 (15). -/
theorem normalized_log_mixture_sobolev {H Ω T : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (ν : Measure T) [IsFiniteMeasure ν] (β K : ℝ) (hβ : 0 < β) (hK : 0 ≤ K)
    (e : T → Ω → ℝ) (k : T → H) (κ : T → ℝ)
    (hκ : Measurable κ) (hκb : ∀ t, 0 ≤ κ t ∧ κ t ≤ 1)
    (hk : AEStronglyMeasurable k ν) (hkb : ∀ᵐ t ∂ν, ‖k t‖ ≤ K)
    (he : ∀ᵐ t ∂ν, GaussianSobolev.has_malliavin_derivative P W (e t) (fun s => (β * e t s) • k t))
    (hem : AEStronglyMeasurable (fun z : T × Ω => e z.1 z.2) (ν.prod P))
    (hen : ∀ t s, 0 ≤ e t s)
    (hei : ∀ s, Integrable (fun t => κ t * e t s) ν)
    (Z : Ω → ℝ) (hZ : ∀ s, Z s = ∫ t, κ t * e t s ∂ν) (hZpos : ∀ s, 0 < Z s)
    (G : Ω → ℝ) (hG : MemLp G 2 P)
    (heb : ∀ᵐ z ∂ν.prod P, e z.1 z.2 ≤ G z.2)
    (hl : MemLp (fun s => Real.log (Z s)) 2 P) :
    let A := fun s => (Z s)⁻¹ • ∫ t, (κ t * e t s) • k t ∂ν
    GaussianSobolev.has_malliavin_derivative P W (fun s => β⁻¹ * Real.log (Z s)) A ∧
      (∀ s, Integrable (fun t => (κ t * e t s) • k t) ν ∧ ‖A s‖ ≤ K) := by
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  let A := fun s => (Z s)⁻¹ • ∫ t, (κ t * e t s) • k t ∂ν
  let dZ := fun s => ∫ t, (β * (κ t * e t s)) • k t ∂ν
  have hw : AEStronglyMeasurable (fun z : T × Ω => κ z.1 * e z.1 z.2) (ν.prod P) :=
    (hκ.comp measurable_fst).aestronglyMeasurable.mul hem
  have hD : AEStronglyMeasurable (fun z : T × Ω => (β * (κ z.1 * e z.1 z.2)) • k z.1) (ν.prod P) :=
    (hw.const_mul β).smul hk.comp_fst
  have hzsob : GaussianSobolev.has_malliavin_derivative P W Z dZ := by
    have hs : ∀ᵐ t ∂ν, GaussianSobolev.has_malliavin_derivative P W
        (fun s => κ t * e t s) (fun s => (β * (κ t * e t s)) • k t) := by
      filter_upwards [he] with t ht
      have hh := sobolev_const_mul P W hW ht (κ t)
      convert hh using 1
      funext s
      rw [smul_smul]
      congr 1
      ring
    have hbound : ∀ᵐ z ∂ν.prod P, |κ z.1 * e z.1 z.2| + ‖(β * (κ z.1 * e z.1 z.2)) • k z.1‖ ≤
        (1 + β * K) * G z.2 := by
      have hkbp : ∀ᵐ z : T × Ω ∂ν.prod P, ‖k z.1‖ ≤ K := Measure.quasiMeasurePreserving_fst.ae hkb
      filter_upwards [heb, hkbp] with z hez hkz
      have hw0 := mul_nonneg (hκb z.1).1 (hen z.1 z.2)
      have hwe : κ z.1 * e z.1 z.2 ≤ e z.1 z.2 := mul_le_of_le_one_left (hen _ _) (hκb _).2
      rw [abs_of_nonneg hw0, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hβ.le hw0)]
      have hn := mul_le_mul_of_nonneg_left hkz (mul_nonneg hβ.le hw0)
      have hc := mul_le_mul_of_nonneg_left (hwe.trans hez) (by positivity : 0 ≤ 1 + β * K)
      nlinarith only [hn, hc]
    have hh := (GaussianSobolev.integral_provider P W hW ν
      (fun t s => κ t * e t s) (fun t s => (β * (κ t * e t s)) • k t)
      hs hw hD (fun s => (1 + β * K) * G s) (hG.const_mul _) hbound).2
    exact GaussianSobolev.has_derivative_congr hh (Eventually.of_forall fun s => (hZ s).symm) EventuallyEq.rfl
  have ha (s : Ω) : Integrable (fun t => (κ t * e t s) • k t) ν ∧ ‖A s‖ ≤ K := by
    have hwi := hei s
    have hki : Integrable (fun t => (κ t * e t s) • k t) ν :=
      hwi.smul_of_top_left (memLp_top_of_bound hk K hkb)
    have hb : ‖∫ t, (κ t * e t s) • k t ∂ν‖ ≤ K * Z s := by
      apply (norm_integral_le_integral_norm _).trans
      rw [hZ, ← integral_const_mul]
      apply integral_mono_ae hki.norm (hwi.const_mul K)
      filter_upwards [hkb] with t ht
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hκb t).1 (hen t s))]
      exact (mul_le_mul_of_nonneg_left ht (mul_nonneg (hκb t).1 (hen t s))).trans_eq (mul_comm _ _)
    refine ⟨hki, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hZpos s))]
    exact (mul_le_mul_of_nonneg_left hb (inv_pos.mpr (hZpos s)).le).trans_eq (by field_simp [(hZpos s).ne'])
  have hdZ (s : Ω) : dZ s = β • ∫ t, (κ t * e t s) • k t ∂ν := by
    simp only [dZ, mul_smul, integral_smul]
  have hlogD : MemLp (fun s => (Z s)⁻¹ • dZ s) 2 P := by
    apply (memLp_const (β * K) : MemLp (fun _ : Ω => β * K) 2 P).mono'
      (hzsob.1.aemeasurable.inv.aestronglyMeasurable.smul hzsob.2.1.aestronglyMeasurable)
    apply Eventually.of_forall
    intro s
    change ‖(Z s)⁻¹ • dZ s‖ ≤ β * K
    rw [hdZ, smul_comm]
    change ‖β • A s‖ ≤ β * K
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left (ha s).2 hβ.le
  have hlog := GaussianSobolev.logarithm_provider P W hW Z dZ hzsob
    (Eventually.of_forall hZpos) hl hlogD
  have hf := sobolev_const_mul P W hW hlog β⁻¹
  refine ⟨GaussianSobolev.has_derivative_congr hf EventuallyEq.rfl ?_, ha⟩
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [hdZ, smul_comm β⁻¹ (Z s)⁻¹, smul_smul β⁻¹ β, inv_mul_cancel₀ hβ.ne', one_smul]

/-- Subtracting two Gaussian Sobolev functions subtracts their derivatives;
pinned ZH-E6 (16). -/
theorem sobolev_sub {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    {f g : Ω → ℝ} {Df Dg : Ω → H}
    (hf : GaussianSobolev.has_malliavin_derivative P W f Df)
    (hg : GaussianSobolev.has_malliavin_derivative P W g Dg) :
    GaussianSobolev.has_malliavin_derivative P W (fun s => f s - g s) (fun s => Df s - Dg s) := by
  have ht := GaussianSobolev.has_derivative_linear P W hW ![f, g] ![Df, Dg]
    (fun j => by fin_cases j; exact hf; exact hg)
    ((ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj 1)
  have ht' : GaussianSobolev.has_malliavin_derivative P W (fun s => f s - g s)
      (fun s => Df s + -Dg s) := by
    simpa only [sub_apply, ContinuousLinearMap.proj_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      sub_zero, zero_sub, one_smul, neg_one_smul] using ht
  simpa only [sub_eq_add_neg] using ht'

/-- Exponentiating the centered energy gives the normalized density derivative;
pinned ZH-E6 (16), with its deterministic loading bound. -/
theorem normalized_density_sobolev {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (β c K : ℝ) (hβ : 0 < β) (k : H)
    {H₀ F₀ : Ω → ℝ} {A : Ω → H}
    (hH : GaussianSobolev.has_malliavin_derivative P W H₀ (fun _ => k))
    (hF : GaussianSobolev.has_malliavin_derivative P W F₀ A)
    (hk : ‖k‖ ≤ K) (hA : ∀ᵐ s ∂P, ‖A s‖ ≤ K)
    (he : MemLp (fun s => Real.exp (β * (H₀ s - F₀ s))) 2 P) :
    GaussianSobolev.has_malliavin_derivative P W
      (fun s => c * Real.exp (β * (H₀ s - F₀ s)))
      (fun s => (β * (c * Real.exp (β * (H₀ s - F₀ s)))) • (k - A s)) := by
  -- The logarithmic normalizer centers the energy derivative before exponentiation.
  have hY := sobolev_const_mul P W hW (sobolev_sub P W hW hH hF) β
  have hDY : MemLp (fun s => Real.exp (β * (H₀ s - F₀ s)) • (β • (k - A s))) 2 P := by
    apply (he.const_mul (β * (2 * K))).mono'
      (he.aestronglyMeasurable.smul (hY.2.1.aestronglyMeasurable))
    filter_upwards [hA] with s hs
    change ‖Real.exp (β * (H₀ s - F₀ s)) • (β • (k - A s))‖ ≤
      β * (2 * K) * Real.exp (β * (H₀ s - F₀ s))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_smul,
      Real.norm_eq_abs, abs_of_pos hβ]
    calc
      _ ≤ Real.exp (β * (H₀ s - F₀ s)) * (β * (2 * K)) := by
        gcongr
        exact (norm_sub_le _ _).trans (by linarith only [hk, hs])
      _ = _ := by ring
  have hh := GaussianSobolev.exponential_provider P W hW _ _ hY he hDY
  have hc := sobolev_const_mul P W hW hh c
  apply GaussianSobolev.has_derivative_congr hc EventuallyEq.rfl
  apply Eventually.of_forall
  intro s
  dsimp only
  simp only [smul_smul]
  congr 1
  ring

/-- Polynomial test growth and the localized exponential density bound justify
the unbounded product in the Gaussian Sobolev graph; pinned ZH-E6 (17). -/
theorem localized_test_density_product_sobolev {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (PolynomialModel β φ.toFun)) [IsProbabilityMeasure P]
    (W : OneLevelNoise → PolynomialModel β φ.toFun → ℝ) (hW : IsIsonormalProcess P W)
    {f ρ : PolynomialModel β φ.toFun → ℝ} {Df Dρ : PolynomialModel β φ.toFun → OneLevelNoise}
    (hf : GaussianSobolev.has_malliavin_derivative P W f Df)
    (hρ : GaussianSobolev.has_malliavin_derivative P W ρ Dρ)
    (C R b c : ℝ) (n : ℕ) (hR : 0 ≤ R) (hb : 0 ≤ b)
    (hmoment : MemLp (fun M => (1 + envelope M) ^ n * Real.exp (c * envelope M)) 2 P)
    (hfb : ∀ M, |f M| + ‖Df M‖ ≤ C * (1 + envelope M) ^ n)
    (hρb : ∀ M, 0 ≤ ρ M ∧ ρ M ≤ R * Real.exp (c * envelope M) ∧ ‖Dρ M‖ ≤ b * ρ M) :
    GaussianSobolev.has_malliavin_derivative P W (fun M => f M * ρ M)
      (fun M => ρ M • Df M + f M • Dρ M) ∧
    ∀ M, |f M * ρ M| + ‖ρ M • Df M + f M • Dρ M‖ ≤
      ((1 + b) * R * C) * ((1 + envelope M) ^ n * Real.exp (c * envelope M)) := by
  let G := fun M : PolynomialModel β φ.toFun =>
    ((1 + b) * R * C) * ((1 + envelope M) ^ n * Real.exp (c * envelope M))
  have hG : MemLp G 2 P := hmoment.const_mul _
  have hbound (M : PolynomialModel β φ.toFun) :
      |f M * ρ M| + (|ρ M| * ‖Df M‖ + |f M| * ‖Dρ M‖) ≤ G M := by
    rw [abs_mul, abs_of_nonneg (hρb M).1]
    have hE : 0 ≤ (1 + envelope M) ^ n :=
      pow_nonneg (add_nonneg zero_le_one ENNReal.toReal_nonneg) _
    calc
      _ ≤ |f M| * ρ M + (ρ M * ‖Df M‖ + |f M| * (b * ρ M)) := by
        gcongr
        exact (hρb M).2.2
      _ = ρ M * (|f M| + ‖Df M‖) + b * ρ M * |f M| := by ring
      _ ≤ ρ M * (|f M| + ‖Df M‖) + b * ρ M * (|f M| + ‖Df M‖) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (norm_nonneg _)) (mul_nonneg hb (hρb M).1))
      _ = (1 + b) * ρ M * (|f M| + ‖Df M‖) := by ring
      _ ≤ (1 + b) * (R * Real.exp (c * envelope M)) * (C * (1 + envelope M) ^ n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hρb M).2.1 (by positivity)) (hfb M)
          (by positivity) (by positivity)
      _ = G M := by dsimp only [G]; ring
  have hp : MemLp (fun M => f M * ρ M) 2 P := by
    apply hG.mono' (hf.1.aestronglyMeasurable.mul hρ.1.aestronglyMeasurable)
    exact Eventually.of_forall fun M => by
      rw [Real.norm_eq_abs]
      exact (le_add_of_nonneg_right (by positivity)).trans (hbound M)
  have hDp : MemLp (fun M => |ρ M| * ‖Df M‖ + |f M| * ‖Dρ M‖) 2 P := by
    apply hG.mono' ((hρ.1.aestronglyMeasurable.norm.mul hf.2.1.aestronglyMeasurable.norm).add
      (hf.1.aestronglyMeasurable.norm.mul hρ.2.1.aestronglyMeasurable.norm))
    exact Eventually.of_forall fun M => by
      change ‖|ρ M| * ‖Df M‖ + |f M| * ‖Dρ M‖‖ ≤ G M
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (le_add_of_nonneg_left (abs_nonneg (f M * ρ M))).trans (hbound M)
  refine ⟨GaussianSobolev.product_provider P W hW f ρ Df Dρ hf hρ hp hDp, fun M => ?_⟩
  apply le_trans (add_le_add_right (norm_add_le _ _) _)
  simpa only [norm_smul, Real.norm_eq_abs] using hbound M

/-- The mollified interval is the difference of the two primitive profiles;
pinned ZH-E6 §7.2, the definition preceding (12). -/
theorem intervalFunction_eq_theta_sub (φ : RealMollifier) (ε : PositiveReal) (r z : ℝ) :
    φ.intervalFunction ε r z = theta φ ε (r - z) - theta φ ε (-z) := by
  have hp := φ.rescale_properties_provider ε
  have hder (a : ℝ) : HasDerivAt (fun a => theta φ ε (a - z)) (φ.rescale ε (a - z)) a := by
    simpa only [Function.comp_def, id_eq, mul_one] using!
      ((GaussianAnalysis.OneJumpLocalization.theta_properties φ ε).2.2 (a - z)).comp a
        ((hasDerivAt_id a).sub_const z)
  rw [(φ.intervalFunction_properties_provider ε r).2.2.1 z |>.2]
  have he (a : ℝ) : φ.rescale ε (z - a) = φ.rescale ε (a - z) := by
    simpa only [neg_sub] using hp.2.1 (a - z)
  simp_rw [he]
  simpa only [zero_sub] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun a _ => hder a) ((hp.1.continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 r)

/-- Each coordinate of the energy loading represents its literal bounded
profile; pinned ZH-E6 (12), (20)–(23). -/
theorem energyTest_profile_ae (φ : RealMollifier) (ε : PositiveReal) (x t : ℝ) (i : Fin 2) :
    (energyTest φ ε x 0 t i : ℝ → ℝ) =ᵐ[volume] profile φ ε x i t := by
  have hat := (φ.tests_coeFn_provider ε (x + t)).2
  have ha := (φ.tests_coeFn_provider ε x).2
  fin_cases i
  · have hi : energyTest φ ε x 0 t 0 = φ.intervalTest ε (x + t) - φ.intervalTest ε x := by
      simp only [energyTest, ite_true, PiLp.add_apply, PiLp.single_apply,
        show (0 : Fin 2) ≠ 1 by decide, ite_false, add_zero]
    change (energyTest φ ε x 0 t 0 : ℝ → ℝ) =ᵐ[volume] profile φ ε x 0 t
    rw [hi]
    filter_upwards [Lp.coeFn_sub (φ.intervalTest ε (x + t)) (φ.intervalTest ε x), hat, ha] with z hs ht hz
    rw [hs, Pi.sub_apply, ht, hz, intervalFunction_eq_theta_sub, intervalFunction_eq_theta_sub]
    change (_ - _) - (_ - _) = _ - _
    ring
  · have hi : energyTest φ ε x 0 t 1 = φ.intervalTest ε (x + t) := by
      simp only [energyTest, ite_true, PiLp.add_apply, PiLp.single_apply,
        show (1 : Fin 2) ≠ 0 by decide, ite_false, zero_add]
    change (energyTest φ ε x 0 t 1 : ℝ → ℝ) =ᵐ[volume] profile φ ε x 1 t
    rw [hi]
    filter_upwards [hat] with z hz
    rw [hz, intervalFunction_eq_theta_sub]
    rfl

/-- Each coordinate of the spatial direction represents the explicit
translated mollifier profile; pinned ZH-E6 (18), (20)–(23). -/
theorem spatialTest_profile_ae (φ : RealMollifier) (ε : PositiveReal) (x t : ℝ) (i : Fin 2) :
    (spatialTest φ ε x t i : ℝ → ℝ) =ᵐ[volume] spatialProfile φ ε x i t := by
  have hat := (φ.tests_coeFn_provider ε (x + t)).1
  have ha := (φ.tests_coeFn_provider ε x).1
  fin_cases i
  · have hi : spatialTest φ ε x t 0 = φ.slopeTest ε (x + t) - φ.slopeTest ε x := by
      simp only [spatialTest, PiLp.add_apply, PiLp.single_apply,
        show (0 : Fin 2) ≠ 1 by decide, ite_true, ite_false, add_zero]
    change (spatialTest φ ε x t 0 : ℝ → ℝ) =ᵐ[volume] spatialProfile φ ε x 0 t
    rw [hi]
    filter_upwards [Lp.coeFn_sub (φ.slopeTest ε (x + t)) (φ.slopeTest ε x), hat, ha] with z hs ht hz
    rw [hs, Pi.sub_apply, ht, hz]
    rfl
  · have hi : spatialTest φ ε x t 1 = φ.slopeTest ε (x + t) := by
      simp only [spatialTest, PiLp.add_apply, PiLp.single_apply,
        show (1 : Fin 2) ≠ 0 by decide, ite_true, ite_false, zero_add]
    change (spatialTest φ ε x t 1 : ℝ → ℝ) =ᵐ[volume] spatialProfile φ ε x 1 t
    rw [hi]
    exact hat

/-- The Hilbert contraction is the sum of the two absolutely integrable
spatial profile pairings; pinned ZH-E6 (20)–(23). -/
theorem energy_spatial_inner_eq_profiles (φ : RealMollifier) (ε : PositiveReal) (x s t : ℝ) :
    inner ℝ (energyTest φ ε x 0 s) (spatialTest φ ε x t) =
      ∑ i : Fin 2, ∫ z, profile φ ε x i s z * spatialProfile φ ε x i t z := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [energyTest_profile_ae φ ε x s i, spatialTest_profile_ae φ ε x t i] with z he hs
  simp only [Real.inner_apply, he, hs]

/-- Centering the Hilbert energy average agrees with centering each bounded
spatial profile before pairing; pinned ZH-E6 (21)–(23). -/
theorem centered_energy_spatial_inner {φ : RealMollifier} (ε : PositiveReal)
    (q : Measure ℝ) [IsProbabilityMeasure q] (x t : ℝ)
    (hk : Integrable (energyTest φ ε x 0) q) :
    inner ℝ (energyTest φ ε x 0 t - ∫ s, energyTest φ ε x 0 s ∂q) (spatialTest φ ε x t) =
      ∑ i : Fin 2, ∫ z, (profile φ ε x i t z - ∫ s, profile φ ε x i s z ∂q) *
        spatialProfile φ ε x i t z := by
  have hp (i : Fin 2) := integrable_bounded_pairing q (profile_properties φ ε x i).1
    (profile_properties φ ε x i).2 (spatial_profile_properties φ ε x t i).2.1
  have hmean : inner ℝ (∫ s, energyTest φ ε x 0 s ∂q) (spatialTest φ ε x t) =
      ∫ s, inner ℝ (energyTest φ ε x 0 s) (spatialTest φ ε x t) ∂q := by
    conv_lhs => rw [real_inner_comm]
    rw [← integral_inner hk]
    exact integral_congr_ae (Eventually.of_forall fun s => real_inner_comm _ _)
  rw [inner_sub_left, energy_spatial_inner_eq_profiles, hmean]
  simp_rw [energy_spatial_inner_eq_profiles]
  rw [integral_finsetSum _ (fun i _ => (hp i).integral_prod_left), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hf : Integrable (fun z => profile φ ε x i t z * spatialProfile φ ε x i t z) :=
    (spatial_profile_properties φ ε x t i).2.1.bdd_mul
      ((profile_properties φ ε x i).1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using (profile_properties φ ε x i).2 t z)
  have hm := (hp i).integral_prod_right
  simp only [integral_mul_const] at hm
  rw [integral_integral_swap (hp i)]
  simp only [integral_mul_const]
  rw [← integral_sub hf hm]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => (sub_mul _ _ _).symm

end KPZHorizon.Zhang
