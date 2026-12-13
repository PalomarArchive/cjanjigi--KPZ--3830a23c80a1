module

public import KPZErgodicity.Main.Green.StationaryMeanExpansion
public import KPZErgodicity.Main.Green.StationaryMean
public import GreensCDRP.MeasureTheory.FiniteWeightedFubini
public import GreensCDRP.Walsh.Defs

@[expose] public section

/-! # Weighted stochastic Fubini for the stationary tested mass

Source labels: `SHE` and `lm:stat`, with lane B repair 1. The terminal spatial
test is interchanged with the physical Walsh convolution on the original
noise/Brownian product, in the filtration enlarged by the initial profile.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace KPZErgodicity

/-- The physical causal terminal integrand is jointly measurable in the
terminal point, sample, and Walsh space-time pair; `SHE`, `lm:stat`. -/
theorem StationaryMean.measurable_terminal_integrand
    {Ω : Type*} [MeasurableSpace Ω]
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (t : ℝ) :
    Measurable (fun v : ℝ × (BrownianStartSample Ω × (ℝ × ℝ)) =>
      if hs : v.2.2.1 ∈ Ioo 0 t then
        GreensCDRP.heat (t - v.2.2.1) (v.1 - v.2.2.2) *
          brownianStartValue 0 (U v.2.1) v.2.2.1 hs.1.le v.2.2.2 else 0) := by
  classical
  let E := {v : ℝ × (BrownianStartSample Ω × (ℝ × ℝ)) | v.2.2.1 ∈ Ioo 0 t}
  let : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have htrue : Measurable (fun v : E =>
      GreensCDRP.heat (t - v.1.2.2.1) (v.1.1 - v.1.2.2.2) *
        brownianStartValue 0 (U v.1.2.1) v.1.2.2.1 v.2.1.le v.1.2.2.2) := by
    have hpath : Measurable (fun v : E => (U v.1.2.1).1) :=
      measurable_subtype_coe.comp (hUm.comp (by fun_prop))
    have hpoint : Measurable (fun v : E =>
        ((⟨v.1.2.2.1 - 0, sub_nonneg.mpr v.2.1.le⟩ : Ici (0 : ℝ)),
          v.1.2.2.2)) := by fun_prop
    exact (GreensCDRP.measurable_heat.comp (show Measurable (fun v : E =>
      (t - v.1.2.2.1, v.1.1 - v.1.2.2.2)) from by fun_prop)).mul
      (continuous_eval.measurable.comp (hpath.prodMk hpoint))
  exact Measurable.dite htrue measurable_const (measurableSet_Ioo.preimage (by fun_prop))

/-- The physical solution minus its initial heat term gives a jointly
measurable stochastic-term version on the Brownian product, with the heat
integrability retained explicitly; `SHE`, `lm:stat`. -/
theorem StationaryMean.measurable_stochastic_term
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (t : ℝ) (ht : 0 < t) :
    (∀ᵐ p ∂P.prod BM, ∀ x,
      Integrable (fun y => GreensCDRP.heat t (x - y) * Real.exp (p.2 y))) ∧
    Measurable (fun v : ℝ × BrownianStartSample Ω =>
      brownianStartValue 0 (U v.2) t ht.le v.1 -
        ∫ y, GreensCDRP.heat t (v.1 - y) * Real.exp (v.2.2 y)) := by
  obtain ⟨_, hheat, _, _, _⟩ :=
    stationary_brownian_start_physical_walsh P W hW Z hZ BM hBM U hU
  refine ⟨?_, ?_⟩
  · filter_upwards [hheat] with p hp
    intro x
    simpa only [KPZInvariance.initialProfile, ContinuousMap.coe_mk,
      sub_zero, zero_mul, add_zero] using hp t ht x
  let : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have hvalue : Measurable (fun v : ℝ × BrownianStartSample Ω =>
      brownianStartValue 0 (U v.2) t ht.le v.1) :=
    continuous_eval.measurable.comp
      (((measurable_subtype_coe.comp hUm).comp measurable_snd).prodMk (by fun_prop))
  have hheat : Measurable (fun v : (ℝ × BrownianStartSample Ω) × ℝ =>
      GreensCDRP.heat t (v.1.1 - v.2) * Real.exp (v.1.2.2 v.2)) :=
    (GreensCDRP.measurable_heat.comp (show Measurable
      (fun v : (ℝ × BrownianStartSample Ω) × ℝ => (t, v.1.1 - v.2)) from by fun_prop)).mul
      (continuous_eval.measurable.comp (show Measurable
        (fun v : (ℝ × BrownianStartSample Ω) × ℝ => (v.1.2.2, v.2)) from by fun_prop)).exp
  exact hvalue.sub hheat.stronglyMeasurable.integral_prod_right'.measurable

private theorem l2_root_le {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (f : A → ℝ) (hi : Integrable (fun q => f q ^ 2) μ)
    (b : ℝ) (hb : 0 ≤ b) (hbound : (∫ q, f q ^ 2 ∂μ) ≤ b ^ 2) :
    (∫⁻ q, ‖f q‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal b := by
  have he (z : ℝ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (z ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg z), sq_abs]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun q => sq_nonneg (f q))),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (fun q => sq_nonneg (f q)))
      (by norm_num), ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left hb).mpr hbound)

private theorem l2_formula {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (f : A → ℝ) (hf : Measurable f) :
    eLpNorm f 2 μ = (∫⁻ q, ‖f q‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf.aestronglyMeasurable

/-- The terminal physical Walsh integrand has the norm envelope
`C exp(|x|) t^(1/4)` uniformly in a bounded time window; `SHE`, `lm:stat`,
lane B repair 1. Its square integrability is retained explicitly. -/
theorem stationary_brownian_start_walsh_norm_bound (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω) (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
        (_hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
        (U : BrownianStartSample Ω → BrownianStartSolution) (_hUm : Measurable U)
        (_hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
        (t : ℝ) (_ht : 0 < t) (_htT : t ≤ T) (x : ℝ),
        let F := fun q : BrownianStartSample Ω × (ℝ × ℝ) =>
          if hs : q.2.1 ∈ Ioo 0 t then GreensCDRP.heat (t - q.2.1) (x - q.2.2) *
            brownianStartValue 0 (U q.1) q.2.1 hs.1.le q.2.2 else 0
        Integrable (fun q => F q ^ 2) ((P.prod BM).prod volume) ∧
        (∫⁻ q, ‖F q‖ₑ ^ 2 ∂(P.prod BM).prod volume) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C * Real.exp |x| * t ^ (1 / 4 : ℝ)) := by
  obtain ⟨K, hK, hbound⟩ := stationary_brownian_start_walsh_product_bound T
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK, ?_⟩
  intro Ω _ P _ W hW Z hZ BM _ hBM U hUm hU t ht htT x
  dsimp only
  obtain ⟨_, hi, _, _, hb⟩ := hbound Ω P W hW Z hZ BM hBM U hUm hU t ht htT x
  refine ⟨hi, l2_root_le _ _ hi _ (by positivity) ?_⟩
  have hquarter : (t ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt t := by
    rw [← Real.rpow_two, ← Real.rpow_mul ht.le]
    norm_num only [show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
    exact (Real.sqrt_eq_rpow t).symm
  have hexp : (Real.exp |x|) ^ 2 = Real.exp (2 * |x|) := by
    rw [← Real.exp_nat_mul]
    norm_num
  calc
    _ ≤ K * Real.exp (2 * |x|) * Real.sqrt t := hb
    _ = (Real.sqrt K * Real.exp |x| * t ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hK.le, hquarter, hexp]

/-- Exponential test decay supplies a strictly positive integrable majorant
for the terminal norm envelope; `SHE`, `lm:stat`, lane B repair 1. -/
theorem StationaryMean.test_weight
    (φ : C(ℝ, ℝ)) (a A : ℝ) (ha : 1 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    let w := fun x : ℝ => Real.exp (-(a - 1) * |x|)
    Measurable w ∧ (∀ x, 0 < w x) ∧ Integrable w ∧
      ∀ x, |φ x| * Real.exp |x| ≤ A * w x := by
  refine ⟨by fun_prop, fun x => Real.exp_pos _,
    StationaryMean.integrable_exp_neg_mul_abs (sub_pos.mpr ha), ?_⟩
  intro x
  calc
    _ ≤ (A * Real.exp (-a * |x|)) * Real.exp |x| :=
      mul_le_mul_of_nonneg_right (hφ x) (Real.exp_nonneg _)
    _ = A * Real.exp (-(a - 1) * |x|) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The spatially tested heat kernel is an ordinary integrable function
at every positive time gap; `SHE`, `lm:stat`, lane B repair 1. -/
theorem StationaryMean.integrable_tested_heat_kernel
    (φ : C(ℝ, ℝ)) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (h y : ℝ) (hh : 0 < h) :
    Integrable (fun x => φ x * GreensCDRP.heat h (x - y)) := by
  have hA : 0 ≤ A := by
    have h0 := (abs_nonneg (φ 0)).trans (hφ 0)
    simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using h0
  have hφbdd (x : ℝ) : ‖φ x‖ ≤ A := by
    rw [Real.norm_eq_abs]
    exact (hφ x).trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
        (abs_nonneg x))) hA).trans_eq (mul_one A))
  have hi := (integrable_gaussianPDFReal y (NNReal.mk h hh.le)).bdd_mul
    φ.continuous.aestronglyMeasurable (ae_of_all _ hφbdd)
  simpa only [GreensCDRP.heat_eq_centered_gaussianPDFReal hh, gaussianPDFReal_sub, zero_add]
    using hi

/-- Weighted stochastic Fubini for the actual Brownian-start solution;
`SHE`, `lm:stat`, lane B repair 1. The terminal integrand and stochastic
term have joint measurable versions, both scalar spatial integrals exist,
and the tested kernel belongs to the same initial-profile Walsh domain.
One Walsh integral is used for every positive terminal time. -/
theorem stationary_brownian_start_weighted_fubini
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    let μ := P.prod BM
    let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
    let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
    ∃ J : GreensCDRP.walshDomain μ 0 G →ₗᵢ[ℝ] Lp ℝ 2 μ,
      GreensCDRP.IsWalshIntegral μ (fun h p => W h p.1) 0 G J ∧
      ∀ (t : ℝ) (ht : 0 < t),
        let F := fun x (q : BrownianStartSample Ω × (ℝ × ℝ)) => φ x *
          (if hs : q.2.1 ∈ Ioo 0 t then GreensCDRP.heat (t - q.2.1) (x - q.2.2) *
            brownianStartValue 0 (U q.1) q.2.1 hs.1.le q.2.2 else 0)
        let Ψ := fun x (p : BrownianStartSample Ω) => φ x *
          (brownianStartValue 0 (U p) t ht.le x -
            ∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y))
        (∀ (s y : ℝ), s ∈ Ioo 0 t →
          Integrable (fun x => φ x * GreensCDRP.heat (t - s) (x - y))) ∧
        (∀ᵐ p ∂μ, ∀ x, Integrable (fun y => GreensCDRP.heat t (x - y) * Real.exp (p.2 y))) ∧
        Measurable (Function.uncurry F) ∧ Measurable (Function.uncurry Ψ) ∧
        (∀ x, ∃ Y : GreensCDRP.walshDomain μ 0 G,
          ((Y : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
            =ᵐ[μ.prod volume] F x ∧ (J Y : BrownianStartSample Ω → ℝ) =ᵐ[μ] Ψ x) ∧
        (∀ᵐ q ∂μ.prod volume, Integrable (fun x => F x q)) ∧
        (∀ᵐ p ∂μ, Integrable (fun x => Ψ x p)) ∧
        ∃ X : GreensCDRP.walshDomain μ 0 G,
          ((X : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
            =ᵐ[μ.prod volume] (fun q =>
              if hs : q.2.1 ∈ Ioo 0 t then
                (∫ x, φ x * GreensCDRP.heat (t - q.2.1) (x - q.2.2)) *
                  brownianStartValue 0 (U q.1) q.2.1 hs.1.le q.2.2 else 0) ∧
          (J X : BrownianStartSample Ω → ℝ) =ᵐ[μ] (fun p => ∫ x, Ψ x p) := by
  classical
  let μ := P.prod BM
  let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
  let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
  obtain ⟨_, hheat, J, hJ, hconv⟩ :=
    stationary_brownian_start_physical_walsh P W hW Z hZ BM hBM U hU
  refine ⟨J, hJ, ?_⟩
  intro t ht
  let H := fun x (q : BrownianStartSample Ω × (ℝ × ℝ)) =>
    if hs : q.2.1 ∈ Ioo 0 t then GreensCDRP.heat (t - q.2.1) (x - q.2.2) *
      brownianStartValue 0 (U q.1) q.2.1 hs.1.le q.2.2 else 0
  let F := fun x (q : BrownianStartSample Ω × (ℝ × ℝ)) => φ x * H x q
  let Ψ := fun x (p : BrownianStartSample Ω) => φ x *
    (brownianStartValue 0 (U p) t ht.le x -
      ∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y))
  have hH : Measurable (Function.uncurry H) :=
    StationaryMean.measurable_terminal_integrand U hUm t
  have hF : Measurable (Function.uncurry F) :=
    (φ.continuous.measurable.comp measurable_fst).mul hH
  have hΨ : Measurable (Function.uncurry Ψ) :=
    (φ.continuous.measurable.comp measurable_fst).mul
      (StationaryMean.measurable_stochastic_term P W hW Z hZ BM hBM U hUm hU t ht).2
  -- Multiply the already constructed physical representatives by the terminal test.
  have hFD (x : ℝ) : ∃ Y : GreensCDRP.walshDomain μ 0 G,
      ((Y : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[μ.prod volume] F x ∧ (J Y : BrownianStartSample Ω → ℝ) =ᵐ[μ] Ψ x := by
    obtain ⟨_, _, Y, hY, hJY⟩ := hconv t ht x
    refine ⟨φ x • Y, ?_, ?_⟩
    · change (((φ x • (Y : Lp ℝ 2 (μ.prod volume))) :
        BrownianStartSample Ω × (ℝ × ℝ) → ℝ)) =ᵐ[μ.prod volume] F x
      filter_upwards [Lp.coeFn_smul (φ x) (Y : Lp ℝ 2 (μ.prod volume)), hY]
        with q hq hrep
      rw [hq, Pi.smul_apply, smul_eq_mul, hrep]
    · rw [map_smul]
      filter_upwards [Lp.coeFn_smul (φ x) (J Y), hJY] with p hp hphysical
      rw [hp, Pi.smul_apply, smul_eq_mul]
      have heq : brownianStartValue 0 (U p) t ht.le x =
          (∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)) + (J Y) p := by
        simpa only [X₀, KPZInvariance.initialProfile, ContinuousMap.coe_mk,
          sub_zero, zero_mul, add_zero]
          using hphysical
      change φ x * (J Y) p = φ x * (_ - _)
      rw [heq, add_sub_cancel_left]
  -- The norm envelope is absorbed by a positive integrable deterministic weight.
  obtain ⟨C, hC, hnorm⟩ := stationary_brownian_start_walsh_norm_bound t
  let w := fun x : ℝ => Real.exp (-(a - 1) * |x|)
  obtain ⟨hwm, hwpos, hwi, hmajorant⟩ :=
    StationaryMean.test_weight φ a A (by linarith only [ha]) hφ
  have hwfin : ∫⁻ x, ENNReal.ofReal (w x) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ (fun x => (hwpos x).le))]
    exact ENNReal.ofReal_lt_top
  have hbound (x : ℝ) :
      (∫⁻ q, ‖F x q‖ₑ ^ 2 ∂μ.prod volume) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (w x) * ENNReal.ofReal (A * C * t ^ (1 / 4 : ℝ)) := by
    have hHx : Measurable (H x) := hH.comp (measurable_prodMk_left (x := x))
    have hFx : Measurable (F x) := hF.comp (measurable_prodMk_left (x := x))
    have hscale : F x = (φ x) • H x := rfl
    rw [← l2_formula _ _ hFx, hscale, eLpNorm_const_smul,
      Real.enorm_eq_ofReal_abs, l2_formula _ _ hHx]
    calc
      _ ≤ ENNReal.ofReal |φ x| *
          ENNReal.ofReal (C * Real.exp |x| * t ^ (1 / 4 : ℝ)) :=
        mul_le_mul' le_rfl (hnorm Ω P W hW Z hZ BM hBM U hUm hU t ht le_rfl x).2
      _ = ENNReal.ofReal (|φ x| * (C * Real.exp |x| * t ^ (1 / 4 : ℝ))) :=
        (ENNReal.ofReal_mul (abs_nonneg _)).symm
      _ ≤ ENNReal.ofReal (w x * (A * C * t ^ (1 / 4 : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (|φ x| * Real.exp |x|) * (C * t ^ (1 / 4 : ℝ)) := by ring
          _ ≤ (A * w x) * (C * t ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (hmajorant x) (by positivity)
          _ = _ := by ring
      _ = _ := ENNReal.ofReal_mul (hwpos x).le
  -- Apply weighted stochastic Fubini in exactly the original Walsh domain.
  obtain ⟨hFi, hΨi, X, hX, hJX⟩ :=
    GreensCDRP.exists_integral_mem_of_isometry_of_weight μ
      (GreensCDRP.walshDomain μ 0 G) (GreensCDRP.isClosed_walshDomain μ 0 G)
      J volume w hwm hwpos hwfin F hF Ψ hΨ (ae_of_all _ hFD)
      (ENNReal.ofReal (A * C * t ^ (1 / 4 : ℝ))) ENNReal.ofReal_lt_top (ae_of_all _ hbound)
  have hheat' : ∀ᵐ p ∂μ, ∀ x,
      Integrable (fun y => GreensCDRP.heat t (x - y) * Real.exp (p.2 y)) := by
    filter_upwards [hheat] with p hp
    intro x
    simpa only [X₀, KPZInvariance.initialProfile, ContinuousMap.coe_mk,
      sub_zero, zero_mul, add_zero] using hp t ht x
  refine ⟨fun s y hs => StationaryMean.integrable_tested_heat_kernel
    φ a A (by linarith only [ha]) hφ (t - s) y (sub_pos.mpr hs.2),
    hheat', hF, hΨ, hFD, hFi, hΨi, X, ?_, hJX⟩
  -- The inner spatial integral is the tested heat kernel acting on the physical solution.
  filter_upwards [hX] with q hq
  rw [hq]
  by_cases hs : q.2.1 ∈ Ioo 0 t
  · simp only [F, H, dite_eq_left hs, ← mul_assoc]
    exact integral_mul_const _ _
  · simp only [F, H, dite_eq_right hs, mul_zero, integral_zero]

/-- First moments and the test envelope make the physical tested mass
integrable on sample × space and on samples; `SHE`, `lm:stat`. -/
theorem stationary_brownian_start_tested_mass_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (a A : ℝ) (ha : 1 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun v : BrownianStartSample Ω × ℝ =>
      φ v.2 * brownianStartValue 0 (U v.1) t ht v.2) ((P.prod BM).prod volume) ∧
    Integrable (fun p => ∫ x, φ x * brownianStartValue 0 (U p) t ht x) (P.prod BM) := by
  let μ := P.prod BM
  obtain ⟨K, hK, hmom⟩ :=
    stationary_brownian_start_power_window_bound 1 t (Or.inr le_rfl)
  have hsec (x : ℝ) : Integrable (fun p => brownianStartValue 0 (U p) t ht x) μ ∧
      (∫ p, brownianStartValue 0 (U p) t ht x ∂μ) ≤ K * Real.exp |x| := by
    have hm := hmom Ω P W hW Z hZ BM hBM U hUm hU ⟨t, ht⟩ le_rfl x
    simp only [Real.rpow_one, one_pow, one_mul] at hm
    exact ⟨hm.1, hm.2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [abs_nonneg x])) hK.le)⟩
  let f := fun v : BrownianStartSample Ω × ℝ =>
    φ v.2 * brownianStartValue 0 (U v.1) t ht v.2
  let : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have hfm : Measurable f := (φ.continuous.measurable.comp measurable_snd).mul
    (continuous_eval.measurable.comp
      (((measurable_subtype_coe.comp hUm).comp measurable_fst).prodMk (by fun_prop)))
  obtain ⟨_, _, hwi, hmajorant⟩ := StationaryMean.test_weight φ a A ha hφ
  have hprod : Integrable f (μ.prod volume) := by
    apply (integrable_prod_iff' hfm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x => (hsec x).1.const_mul (φ x)), ?_⟩
    apply (hwi.const_mul (A * K)).mono'
      hfm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (integral_nonneg (fun p => norm_nonneg _))]
    have heq : (fun p => ‖f (p, x)‖) =
        (fun p => |φ x| * brownianStartValue 0 (U p) t ht x) := by
      funext p
      exact (abs_mul (φ x) _).trans
        (congrArg (fun z => |φ x| * z) (abs_of_pos ((U p).2 _)))
    rw [heq, integral_const_mul]
    calc
      _ ≤ |φ x| * (K * Real.exp |x|) :=
        mul_le_mul_of_nonneg_left (hsec x).2 (abs_nonneg _)
      _ = (|φ x| * Real.exp |x|) * K := by ring
      _ ≤ (A * Real.exp (-(a - 1) * |x|)) * K :=
        mul_le_mul_of_nonneg_right (hmajorant x) hK.le
      _ = _ := by ring
  exact ⟨hprod, hprod.integral_prod_left⟩

/-- The tested physical mass satisfies `X_t - X_0 = D_t + M_t`, where
`M_t` is the Walsh integral of the spatially tested heat kernel times the
actual solution; `SHE`, `lm:stat`, lane B repair 1. All spatial integrals
and sample integrability are explicit, with one Walsh integral for every
positive terminal time. -/
theorem stationary_brownian_start_tested_mass_expansion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    let μ := P.prod BM
    let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
    let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
    ∃ J : GreensCDRP.walshDomain μ 0 G →ₗᵢ[ℝ] Lp ℝ 2 μ,
      GreensCDRP.IsWalshIntegral μ (fun h p => W h p.1) 0 G J ∧
      ∀ (t : ℝ) (ht : 0 < t),
        let H := fun (p : BrownianStartSample Ω) x =>
          ∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)
        (∀ (s y : ℝ), s ∈ Ioo 0 t →
          Integrable (fun x => φ x * GreensCDRP.heat (t - s) (x - y))) ∧
        ∃ X : GreensCDRP.walshDomain μ 0 G,
          ((X : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
            =ᵐ[μ.prod volume] (fun q =>
              if hs : q.2.1 ∈ Ioo 0 t then
                (∫ x, φ x * GreensCDRP.heat (t - q.2.1) (x - q.2.2)) *
                  brownianStartValue 0 (U q.1) q.2.1 hs.1.le q.2.2 else 0) ∧
          Integrable (fun p => ∫ x, φ x * brownianStartValue 0 (U p) t ht.le x) μ ∧
          Integrable (fun p => ∫ x, φ x * Real.exp (p.2 x)) μ ∧
          Integrable (fun p => ∫ x, φ x * H p x) μ ∧
          Integrable (fun p => ∫ x, φ x * (H p x - Real.exp (p.2 x))) μ ∧
          Integrable (J X : BrownianStartSample Ω → ℝ) μ ∧
          (∀ᵐ p ∂μ,
            (∀ x, Integrable (fun y => GreensCDRP.heat t (x - y) * Real.exp (p.2 y))) ∧
            Integrable (fun x => φ x * brownianStartValue 0 (U p) t ht.le x) ∧
            Integrable (fun x => φ x * Real.exp (p.2 x)) ∧
            Integrable (fun x => φ x * H p x) ∧
            Integrable (fun x => φ x * (H p x - Real.exp (p.2 x))) ∧
            Integrable (fun x => φ x * (brownianStartValue 0 (U p) t ht.le x - H p x)) ∧
            (J X) p = ∫ x, φ x * (brownianStartValue 0 (U p) t ht.le x - H p x) ∧
            (∫ x, φ x * brownianStartValue 0 (U p) t ht.le x) =
              (∫ x, φ x * H p x) + (J X) p ∧
            (∫ x, φ x * brownianStartValue 0 (U p) t ht.le x) -
                (∫ x, φ x * Real.exp (p.2 x)) =
              (∫ x, φ x * (H p x - Real.exp (p.2 x))) + (J X) p) := by
  let μ := P.prod BM
  obtain ⟨J, hJ, hFubini⟩ :=
    stationary_brownian_start_weighted_fubini P W hW Z hZ BM hBM U hUm hU φ a A ha hφ
  refine ⟨J, hJ, ?_⟩
  intro t ht
  let H := fun (p : BrownianStartSample Ω) x =>
    ∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)
  -- The stochastic Fubini theorem supplies scalar integrability and the tested representative.
  obtain ⟨hkernel, hheat, _, _, _, _, hΨi, X, hX, hJX⟩ := hFubini t ht
  have hmass := stationary_brownian_start_tested_mass_integrable
    P W hW Z hZ BM hBM U hUm hU φ a A (by linarith only [ha]) hφ t ht.le
  have hinitial := brownian_initial_tested_mass_domain
    BM hBM φ hφpos a A (by linarith only [ha]) hφ
  have hinitialP : ∀ᵐ p ∂μ, Integrable (fun x => φ x * Real.exp (p.2 x)) :=
    ((Measure.quasiMeasurePreserving_snd (μ := P) (ν := BM)).ae hinitial).mono
      (fun _ hp => hp.1)
  -- Integrate the physical equation, keeping the deterministic heat term integrable.
  have hpath : ∀ᵐ p ∂μ,
      Integrable (fun x => φ x * H p x) ∧
      Integrable (fun x => φ x * (H p x - Real.exp (p.2 x))) ∧
      (∫ x, φ x * brownianStartValue 0 (U p) t ht.le x) =
        (∫ x, φ x * H p x) + (J X) p ∧
      (∫ x, φ x * (H p x - Real.exp (p.2 x))) =
        (∫ x, φ x * H p x) - (∫ x, φ x * Real.exp (p.2 x)) := by
    filter_upwards [hmass.1.prod_right_ae, hinitialP, hΨi, hJX] with p hmi h0i hsi hstoch
    have heq : (fun x => φ x * H p x) = (fun x =>
        φ x * brownianStartValue 0 (U p) t ht.le x -
          φ x * (brownianStartValue 0 (U p) t ht.le x - H p x)) := by
      funext x
      ring
    have hhi : Integrable (fun x => φ x * H p x) := heq ▸ hmi.sub hsi
    have hdi : Integrable (fun x => φ x * (H p x - Real.exp (p.2 x))) := by
      have hi : Integrable (fun x => φ x * H p x - φ x * Real.exp (p.2 x)) := hhi.sub h0i
      simpa only [mul_sub] using hi
    have hmass_eq : (∫ x, φ x * brownianStartValue 0 (U p) t ht.le x) =
        (∫ x, φ x * H p x) + (J X) p := by
      have hs : (J X) p = (∫ x, φ x * brownianStartValue 0 (U p) t ht.le x) -
          (∫ x, φ x * H p x) := by
        change (J X) p = ∫ x, φ x * (brownianStartValue 0 (U p) t ht.le x - H p x)
          at hstoch
        simpa only [mul_sub, integral_sub hmi hhi] using hstoch
      linarith only [hs]
    refine ⟨hhi, hdi, hmass_eq, ?_⟩
    simp only [mul_sub, integral_sub hhi h0i]
  -- Sample integrability follows from first moments and the Walsh L² image.
  have h0P : Integrable (fun p : BrownianStartSample Ω => ∫ x, φ x * Real.exp (p.2 x)) μ := by
    have hi := (brownian_tested_exponential_integrable BM hBM φ
      (fun x => (hφpos x).le) a A 1 (by linarith only [ha]) hφ).2.1
    simpa only [one_mul] using hi.comp_snd P
  have hMi : Integrable (J X : BrownianStartSample Ω → ℝ) μ :=
    MemLp.integrable (by norm_num) (Lp.memLp (J X))
  have hHi : Integrable (fun p => ∫ x, φ x * H p x) μ :=
    (hmass.2.sub hMi).congr (hpath.mono (fun p hp => by
      change (∫ x, φ x * brownianStartValue 0 (U p) t ht.le x) - (J X) p =
        ∫ x, φ x * H p x
      linarith only [hp.2.2.1]))
  have hDi : Integrable (fun p => ∫ x, φ x * (H p x - Real.exp (p.2 x))) μ :=
    (hHi.sub h0P).congr (hpath.mono (fun _ hp => hp.2.2.2.symm))
  refine ⟨hkernel, X, hX, hmass.2, h0P, hHi, hDi, hMi, ?_⟩
  filter_upwards [hheat, hmass.1.prod_right_ae, hinitialP, hΨi, hJX, hpath]
    with p hheatp hmi h0i hsi hstoch hp
  refine ⟨hheatp, hmi, h0i, hp.1, hp.2.1, hsi, hstoch, hp.2.2.1, ?_⟩
  rw [hp.2.2.1, hp.2.2.2]
  ring

end KPZErgodicity

end
