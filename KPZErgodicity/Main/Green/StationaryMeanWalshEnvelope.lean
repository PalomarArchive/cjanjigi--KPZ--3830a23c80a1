module

public import KPZErgodicity.Main.Green.StationaryMeanWeightedFubini
import Mathlib.MeasureTheory.Function.UniformIntegrable

@[expose] public section

/-! # Mixed moment envelope for the stationary tested Walsh integrand

Source: `SHE`, `lm:stat`, lane B repair 1. The heat test retains its
exponential decay; the physical solution contributes the twelfth-root
Brownian envelope. Their product is square integrable in time and space.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZErgodicity

/-- Heat averaging preserves the test's exponential decay uniformly for
variance at most one; `SHE`, `lm:stat`, lane B repair 1. The actual Lebesgue
heat integral remains integrable. -/
theorem StationaryMean.tested_heat_exp_bound
    (φ : C(ℝ, ℝ)) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|))
    (h y : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) :
    Integrable (fun x => φ x * GreensCDRP.heat h (x - y)) ∧
    |∫ x, φ x * GreensCDRP.heat h (x - y)| ≤
      (A * (2 * Real.exp (a ^ 2 / 2))) * Real.exp (-a * |y|) := by
  have hA : 0 ≤ A := by
    simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using
      (abs_nonneg (φ 0)).trans (hφ 0)
  have hi := integrable_tested_heat_kernel φ a A ha hφ h y hh
  obtain ⟨hgi, hgb⟩ := gaussian_integral_exp_abs_le 0 ⟨h, hh.le⟩ 1 a hh1 ha.le
  simp only [abs_zero, mul_zero, Real.exp_zero, mul_one, one_mul] at hgb
  have hheat : Integrable (fun z => GreensCDRP.heat h z * Real.exp (a * |z|)) := by
    simpa only [GreensCDRP.heat_sub_comm h _ 0, sub_zero] using
      (integrable_gaussian_iff_heat h hh 0 _).mp hgi
  have hheatb : (∫ z, GreensCDRP.heat h z * Real.exp (a * |z|)) ≤
      2 * Real.exp (a ^ 2 / 2) := by
    have he := integral_gaussian_eq_heat h hh 0 _ hgi
    simp only [GreensCDRP.heat_sub_comm h _ 0, sub_zero] at he
    exact he ▸ hgb
  refine ⟨hi, ?_⟩
  -- Translate the heat variable, then use |y| ≤ |z+y| + |z|.
  rw [← integral_add_right_eq_self (fun x => φ x * GreensCDRP.heat h (x - y)) y]
  simp only [add_sub_cancel_right]
  calc
    _ ≤ ∫ z, ‖φ (z + y) * GreensCDRP.heat h z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (A * Real.exp (-a * |y|)) *
        (GreensCDRP.heat h z * Real.exp (a * |z|)) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (hheat.const_mul _) (ae_of_all _ fun z => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (GreensCDRP.HeatKernel.heat_nonneg h z)]
      have habs : |y| ≤ |z + y| + |z| := by
        simpa only [add_sub_cancel_left] using abs_sub (z + y) z
      have he : -a * |z + y| ≤ -a * |y| + a * |z| := by
        nlinarith only [mul_le_mul_of_nonneg_left habs ha.le]
      calc
        _ ≤ (A * Real.exp (-a * |z + y|)) * GreensCDRP.heat h z :=
          mul_le_mul_of_nonneg_right (hφ _) (GreensCDRP.HeatKernel.heat_nonneg h z)
        _ ≤ (A * Real.exp (-a * |y| + a * |z|)) * GreensCDRP.heat h z :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hA)
            (GreensCDRP.HeatKernel.heat_nonneg h z)
        _ = _ := by rw [Real.exp_add]; ring
    _ = (A * Real.exp (-a * |y|)) *
        (∫ z, GreensCDRP.heat h z * Real.exp (a * |z|)) := integral_const_mul _ _
    _ ≤ (A * Real.exp (-a * |y|)) * (2 * Real.exp (a ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hheatb (mul_nonneg hA (Real.exp_nonneg _))
    _ = _ := by ring

/-- The zero-time value of the continuous test obeys the same coefficient
as its positive-time heat averages; `SHE`, `lm:stat`, lane B repair 1. -/
theorem StationaryMean.test_exp_bound_at_zero
    (φ : C(ℝ, ℝ)) (a A : ℝ)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) (y : ℝ) :
    |φ y| ≤ (A * (2 * Real.exp (a ^ 2 / 2))) * Real.exp (-a * |y|) := by
  have hA : 0 ≤ A := by
    simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using
      (abs_nonneg (φ 0)).trans (hφ 0)
  have hc : 1 ≤ 2 * Real.exp (a ^ 2 / 2) := by
    have he := Real.one_le_exp (div_nonneg (sq_nonneg a) (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [he]
  exact (hφ y).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hA hc) (Real.exp_nonneg _))

/-- The positive-time tested heat integral extends continuously to the
original test at time zero; `SHE`, `lm:stat`, lane B repair 1. -/
theorem StationaryMean.tested_heat_tendsto_zero
    (φ : C(ℝ, ℝ)) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) (y : ℝ) :
    (∀ h : ℝ≥0, 0 < h → Integrable (fun x => φ x * GreensCDRP.heat h (x - y))) ∧
    Tendsto (fun h : ℝ≥0 => ∫ x, φ x * GreensCDRP.heat h (x - y))
      (𝓝[>] 0) (𝓝 (φ y)) := by
  have hA : 0 ≤ A := by
    simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using
      (abs_nonneg (φ 0)).trans (hφ 0)
  have hb (x : ℝ) : ‖φ x‖ ≤ A := by
    rw [Real.norm_eq_abs]
    exact (hφ x).trans (mul_le_of_le_one_right hA
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ha.le) (abs_nonneg x))))
  have hmap (h : ℝ≥0) : (gaussianReal 0 1).map
      (fun z : ℝ => y + Real.sqrt (h : ℝ) * z) = gaussianReal y h := by
    rw [show (fun z : ℝ => y + Real.sqrt (h : ℝ) * z) =
      (fun z : ℝ => y + z) ∘ (fun z : ℝ => Real.sqrt (h : ℝ) * z) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      mul_zero, mul_one, gaussianReal_map_const_add, zero_add]
    congr 1
    exact Subtype.ext (Real.sq_sqrt h.2)
  -- Couple every heat law to the same standard Gaussian variable.
  have he (h : ℝ≥0) : (∫ x, φ x ∂gaussianReal y h) =
      ∫ z : ℝ, φ (y + Real.sqrt (h : ℝ) * z) ∂gaussianReal 0 1 := by
    rw [← hmap h]
    exact integral_map (by fun_prop) φ.continuous.aestronglyMeasurable
  have hl := tendsto_integral_filter_of_dominated_convergence
    (μ := gaussianReal 0 1) (l := 𝓝 (0 : ℝ≥0)) (fun _ => A)
    (F := fun h : ℝ≥0 => fun z : ℝ => φ (y + Real.sqrt (h : ℝ) * z))
    (f := fun _ => φ y)
    (Eventually.of_forall fun h => (by fun_prop : Continuous
      (fun z : ℝ => φ (y + Real.sqrt (h : ℝ) * z))).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => hb _)
    (integrable_const _) (ae_of_all _ fun z => ?_)
  · refine ⟨fun h hh => integrable_tested_heat_kernel φ a A ha hφ h y hh, ?_⟩
    have hg : Tendsto (fun h : ℝ≥0 => ∫ x, φ x ∂gaussianReal y h)
        (𝓝 (0 : ℝ≥0)) (𝓝 (φ y)) := by
      simpa only [← he, integral_const, probReal_univ, one_smul] using hl
    apply (hg.mono_left inf_le_left).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hi : Integrable φ (gaussianReal y h) :=
      (integrable_const A).mono' φ.continuous.aestronglyMeasurable (ae_of_all _ hb)
    calc
      _ = ∫ x, GreensCDRP.heat h (y - x) * φ x :=
        integral_gaussian_eq_heat h hh y (fun x => φ x) hi
      _ = _ := integral_congr_ae (ae_of_all _ fun x => by
        rw [GreensCDRP.heat_sub_comm, mul_comm])
  · have hs := (Real.continuous_sqrt.comp NNReal.continuous_coe).tendsto (0 : ℝ≥0)
    have harg : Tendsto (fun h : ℝ≥0 => y + Real.sqrt (h : ℝ) * z)
        (𝓝 0) (𝓝 y) := by
      simpa only [Function.comp_apply, NNReal.coe_zero, Real.sqrt_zero, zero_mul, add_zero] using
        (tendsto_const_nhds (x := y)).add (hs.mul_const z)
    exact (φ.continuous.tendsto y).comp harg

private theorem section_root_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : Measurable f) (hpos : ∀ p, 0 < f p)
    (q K y : ℝ) (hq : 0 < q) (hK : 0 < K)
    (hi : Integrable (fun p => f p ^ q) μ)
    (hb : (∫ p, f p ^ q ∂μ) ≤ K * Real.exp (q ^ 2 * |y| / 2)) :
    eLpNorm f (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (K ^ (1 / q) * Real.exp (q * |y| / 2)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le]
  have he (p : α) : ‖f p‖ₑ ^ q = ENNReal.ofReal (f p ^ q) := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_pos (hpos p),
      ENNReal.ofReal_rpow_of_pos (hpos p)]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun p => Real.rpow_nonneg (hpos p).le q)]
  calc
    _ ≤ ENNReal.ofReal (K * Real.exp (q ^ 2 * |y| / 2)) ^ (1 / q : ℝ) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hb) (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.mul_rpow hK.le (Real.exp_nonneg _), ← Real.exp_mul]
      congr 3
      field_simp

/-- Section Lq bounds are the qth roots of the accepted physical moment
bound, uniformly up to time zero; `SHE`, `lm:stat`, lane B repair 1. -/
theorem stationary_brownian_start_section_norm_bound
    (q T : ℝ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω) (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
        (_hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
        (U : BrownianStartSample Ω → BrownianStartSolution) (_hUm : Measurable U)
        (_hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
        (s : Ici (0 : ℝ)) (_hsT : (s : ℝ) ≤ T) (y : ℝ),
        MemLp (fun p => brownianStartValue 0 (U p) s s.2 y) (ENNReal.ofReal q) (P.prod BM) ∧
        eLpNorm (fun p => brownianStartValue 0 (U p) s s.2 y) (ENNReal.ofReal q) (P.prod BM) ≤
          ENNReal.ofReal (C * Real.exp (q * |y| / 2)) := by
  obtain ⟨K, hK, hmom⟩ := stationary_brownian_start_power_window_bound q T (Or.inr hq)
  refine ⟨K ^ (1 / q), Real.rpow_pos_of_pos hK _, ?_⟩
  intro Ω _ P _ W hW Z hZ BM _ hBM U hUm hU s hsT y
  have hf : Measurable (fun p => brownianStartValue 0 (U p) s s.2 y) :=
    (ContinuousMap.measurable_eval _).comp (measurable_subtype_coe.comp hUm)
  have hb := section_root_bound (P.prod BM) _ hf
    (fun p => (U p).2 _) q K y (zero_lt_one.trans_le hq) hK
    (hmom Ω P W hW Z hZ BM hBM U hUm hU s hsT y).1
    (hmom Ω P W hW Z hZ BM hBM U hUm hU s hsT y).2
  exact ⟨hb.trans_lt ENNReal.ofReal_lt_top, hb⟩

private theorem integrate_section_envelope
    (N : ℝ × ℝ → ℝ≥0∞) (t D d : ℝ) (hD : 0 ≤ D)
    (hN : ∀ q, N q ≤ (Ioo 0 t).indicator
      (fun _ => ENNReal.ofReal (D * Real.exp (-d * |q.2|))) q.1)
    (S : Set ℝ) (hS : MeasurableSet S) :
    (∫⁻ q in {q : ℝ × ℝ | q.2 ∈ S}, N q ^ 2) ≤
      ENNReal.ofReal (D ^ 2) * ENNReal.ofReal t *
        ∫⁻ y in S, ENNReal.ofReal (Real.exp (-(2 * d) * |y|)) := by
  rw [← lintegral_indicator (show MeasurableSet {q : ℝ × ℝ | q.2 ∈ S} from
    hS.preimage measurable_snd)]
  calc
    _ ≤ ∫⁻ q : ℝ × ℝ, (Ioo 0 t).indicator (fun _ => (1 : ℝ≥0∞)) q.1 *
        S.indicator (fun y => ENNReal.ofReal (D ^ 2) *
          ENNReal.ofReal (Real.exp (-(2 * d) * |y|))) q.2 := by
      apply lintegral_mono
      intro q
      by_cases hy : q.2 ∈ S
      · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem
          (show q ∈ {q : ℝ × ℝ | q.2 ∈ S} from hy)]
        by_cases hs : q.1 ∈ Ioo 0 t
        · simp only [Set.indicator_of_mem hs, one_mul]
          have hb := pow_le_pow_left' (hN q) 2
          simp only [Set.indicator_of_mem hs] at hb
          refine hb.trans_eq ?_
          rw [← ENNReal.ofReal_pow (mul_nonneg hD (Real.exp_nonneg _)),
            mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ← Real.exp_nat_mul]
          congr 3
          ring
        · have hz := hN q
          simp only [Set.indicator_of_notMem hs] at hz ⊢
          rw [le_zero_iff.mp hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
      · simp only [Set.indicator_of_notMem hy, Set.indicator_of_notMem
          (show q ∉ {q : ℝ × ℝ | q.2 ∈ S} from hy), mul_zero, le_refl]
    _ = _ := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        lintegral_prod_mul
          (f := (Ioo 0 t).indicator (fun _ => (1 : ℝ≥0∞)))
          (g := S.indicator (fun y : ℝ => ENNReal.ofReal (D ^ 2) *
            ENNReal.ofReal (Real.exp (-(2 * d) * |y|))))
          ((measurable_const.indicator measurableSet_Ioo).aemeasurable)
          (((by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal (D ^ 2) *
            ENNReal.ofReal (Real.exp (-(2 * d) * |y|))))).indicator hS).aemeasurable,
        lintegral_indicator measurableSet_Ioo, setLIntegral_const, one_mul,
        Real.volume_Ioo, sub_zero, lintegral_indicator hS,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ring

/-- The exponential spatial majorant has vanishing tails; `SHE`, `lm:stat`,
lane B repair 1. This is the same majorant used in the mixed norm. -/
theorem StationaryMean.exp_spatial_tail_tendsto (d : ℝ) (hd : 0 < d) :
    Tendsto (fun R : ℝ => ∫⁻ y in {y : ℝ | R < |y|},
      ENNReal.ofReal (Real.exp (-d * |y|))) atTop (𝓝 0) := by
  have hi := integrable_exp_neg_mul_abs hd
  have hfin : (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-d * |y|))) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ => Real.exp_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have ht := tendsto_lintegral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (l := atTop) (fun y => ENNReal.ofReal (Real.exp (-d * |y|)))
    (F := fun R : ℝ => {y : ℝ | R < |y|}.indicator
      (fun y => ENNReal.ofReal (Real.exp (-d * |y|))))
    (f := fun _ => 0)
    (Eventually.of_forall fun R => (show Measurable
      ({y : ℝ | R < |y|}.indicator (fun y => ENNReal.ofReal (Real.exp (-d * |y|)))) from
        (by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-d * |y|)))).indicator
          (measurableSet_lt measurable_const (by fun_prop))))
    (Eventually.of_forall fun R => ae_of_all _ fun y => by
      by_cases hy : y ∈ {y : ℝ | R < |y|}
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        exact zero_le)
    hfin (ae_of_all _ fun y => ?_)
  · have hset (R : ℝ) : MeasurableSet {y : ℝ | R < |y|} :=
      measurableSet_lt measurable_const measurable_abs
    simpa only [lintegral_indicator (hset _), lintegral_zero] using ht
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop |y|] with R hR
    exact (Set.indicator_of_notMem
      (show y ∉ {y : ℝ | R < |y|} from not_lt.mpr hR) _).symm

/-- The actual tested causal integrand has an L12 section envelope, a
mixed norm of order t, and vanishing spatial tails; `SHE`, `lm:stat`, lane B
repair 1. Any `Lp` class with the exact Fubini representative has this bound. -/
theorem stationary_brownian_start_tested_walsh_envelope
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    ∃ D : ℝ, 0 < D ∧
      Integrable (fun y : ℝ => Real.exp (-(2 * (a - 6)) * |y|)) ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω) (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
        (_hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
        (U : BrownianStartSample Ω → BrownianStartSolution) (_hUm : Measurable U)
        (_hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
        (t : ℝ) (_ht : 0 < t) (_ht1 : t ≤ 1),
        let μ := P.prod BM
        let K := fun q : BrownianStartSample Ω × (ℝ × ℝ) =>
          if hs : q.2.1 ∈ Ioo 0 t then
            (∫ x, φ x * GreensCDRP.heat (t - q.2.1) (x - q.2.2)) *
              brownianStartValue 0 (U q.1) q.2.1 hs.1.le q.2.2 else 0
        (∀ s y : ℝ, s ∈ Ioo 0 t →
          Integrable (fun x => φ x * GreensCDRP.heat (t - s) (x - y))) ∧
        (∀ q, eLpNorm (fun p => K (p, q)) 12 μ ≤
          (Ioo 0 t).indicator (fun _ => ENNReal.ofReal
            (D * Real.exp (-(a - 6) * |q.2|))) q.1) ∧
        (∀ X : Lp ℝ 2 (μ.prod volume), (X : BrownianStartSample Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ.prod volume] K →
          GreensCDRP.walshMNormSq μ 12 X ≤
            ENNReal.ofReal (D ^ 2 * (1 + ∫ y : ℝ, Real.exp (-(2 * (a - 6)) * |y|))) *
              ENNReal.ofReal t) ∧
        (∀ R : ℝ, (∫⁻ q in {q : ℝ × ℝ | R < |q.2|},
          eLpNorm (fun p => K (p, q)) 12 μ ^ 2) ≤
          ENNReal.ofReal (D ^ 2) * ENNReal.ofReal t *
            ∫⁻ y in {y : ℝ | R < |y|}, ENNReal.ofReal (Real.exp (-(2 * (a - 6)) * |y|))) ∧
        Tendsto (fun R : ℝ => ∫⁻ q in {q : ℝ × ℝ | R < |q.2|},
          eLpNorm (fun p => K (p, q)) 12 μ ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC, hsection⟩ := stationary_brownian_start_section_norm_bound 12 1 (by norm_num)
  have hA : 0 < A := by
    have he := (abs_pos.mpr (hφpos 0).ne').trans_le (hφ 0)
    simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using he
  let D := (A * (2 * Real.exp (a ^ 2 / 2))) * C
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, StationaryMean.integrable_exp_neg_mul_abs
    (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr ha)), ?_⟩
  intro Ω _ P _ W hW Z hZ BM _ hBM U hUm hU t ht ht1 μ K
  have hpoint (q : ℝ × ℝ) : eLpNorm (fun p => K (p, q)) 12 μ ≤
      (Ioo 0 t).indicator (fun _ => ENNReal.ofReal
        (D * Real.exp (-(a - 6) * |q.2|))) q.1 := by
    by_cases hs : q.1 ∈ Ioo 0 t
    · simp only [K, dite_eq_left hs, Set.indicator_of_mem hs]
      rw [show (fun p : BrownianStartSample Ω => _ * brownianStartValue 0 (U p) q.1 hs.1.le q.2) =
        (∫ x, φ x * GreensCDRP.heat (t - q.1) (x - q.2)) •
          (fun p => brownianStartValue 0 (U p) q.1 hs.1.le q.2) from rfl,
        eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
      have hh := (StationaryMean.tested_heat_exp_bound φ a A
        (by linarith only [ha]) hφ (t - q.1) q.2 (sub_pos.mpr hs.2)
        ((sub_le_self t hs.1.le).trans ht1)).2
      have hu := (hsection Ω P W hW Z hZ BM hBM U hUm hU
        ⟨q.1, hs.1.le⟩ (hs.2.le.trans ht1) q.2).2
      norm_num only [ENNReal.ofReal_ofNat, show (12 : ℝ) * |q.2| / 2 = 6 * |q.2| by ring] at hu
      calc
        _ ≤ ENNReal.ofReal ((A * (2 * Real.exp (a ^ 2 / 2))) * Real.exp (-a * |q.2|)) *
            ENNReal.ofReal (C * Real.exp (6 * |q.2|)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hh) hu
        _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [D]
          rw [mul_mul_mul_comm, ← Real.exp_add]
          congr 2
          ring
    · simp only [K, dite_eq_right hs, Set.indicator_of_notMem hs]
      exact le_of_eq eLpNorm_fun_zero
  have hi := StationaryMean.integrable_exp_neg_mul_abs
    (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr ha))
  have he : (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(2 * (a - 6)) * |y|))) =
      ENNReal.ofReal (∫ y : ℝ, Real.exp (-(2 * (a - 6)) * |y|)) :=
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.exp_nonneg _)).symm
  have htail (R : ℝ) := integrate_section_envelope _ t D (a - 6) hD.le hpoint
    {y : ℝ | R < |y|} (measurableSet_lt measurable_const (by fun_prop))
  refine ⟨fun s y hs => StationaryMean.integrable_tested_heat_kernel
    φ a A (by linarith only [ha]) hφ (t - s) y (sub_pos.mpr hs.2),
    hpoint, ?_, htail, ?_⟩
  · intro X hX
    rw [GreensCDRP.walshMNormSq_congr_ae μ 12 X K hX]
    have hb := integrate_section_envelope _ t D (a - 6) hD.le hpoint univ MeasurableSet.univ
    simp only [mem_univ, ofPred_true, Measure.restrict_univ, he] at hb
    refine hb.trans ?_
    rw [mul_right_comm, ← ENNReal.ofReal_mul (sq_nonneg D)]
    gcongr
    exact le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
  · have hl := ENNReal.Tendsto.const_mul (StationaryMean.exp_spatial_tail_tendsto
      (2 * (a - 6)) (by linarith only [ha]))
        (a := ENNReal.ofReal (D ^ 2) * ENNReal.ofReal t)
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    simp only [mul_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => zero_le) htail

/-- The Walsh witness constructed in the tested-mass expansion satisfies
the squared mixed L12 bound `C t`; `SHE`, `lm:stat`, lane B repair 1.
The coefficient is independent of the stochastic model and of t. -/
theorem stationary_brownian_start_tested_walsh_mixed_bound
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω) (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
        (_hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
        (U : BrownianStartSample Ω → BrownianStartSolution) (_hUm : Measurable U)
        (_hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p)),
        let μ := P.prod BM
        let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
        let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
        ∃ J : GreensCDRP.walshDomain μ 0 G →ₗᵢ[ℝ] Lp ℝ 2 μ,
          GreensCDRP.IsWalshIntegral μ (fun h p => W h p.1) 0 G J ∧
          ∀ (t : ℝ) (_ht : 0 < t) (_ht1 : t ≤ 1),
            (∀ s y : ℝ, s ∈ Ioo 0 t →
              Integrable (fun x => φ x * GreensCDRP.heat (t - s) (x - y))) ∧
            ∃ X : GreensCDRP.walshDomain μ 0 G,
              ((X : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
                =ᵐ[μ.prod volume] (fun q =>
                  if hs : q.2.1 ∈ Ioo 0 t then
                    (∫ x, φ x * GreensCDRP.heat (t - q.2.1) (x - q.2.2)) *
                      brownianStartValue 0 (U q.1) q.2.1 hs.1.le q.2.2 else 0) ∧
              GreensCDRP.walshMNormSq μ 12 X ≤ ENNReal.ofReal C * ENNReal.ofReal t ∧
              Integrable (J X : BrownianStartSample Ω → ℝ) μ := by
  obtain ⟨D, hD, hi, hbound⟩ :=
    stationary_brownian_start_tested_walsh_envelope φ hφpos a A ha hφ
  let C := D ^ 2 * (1 + ∫ y : ℝ, Real.exp (-(2 * (a - 6)) * |y|))
  have hC : 0 < C := mul_pos (sq_pos_of_pos hD)
    (add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun _ => Real.exp_nonneg _))
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ W hW Z hZ BM _ hBM U hUm hU μ X₀ G
  obtain ⟨J, hJ, hexp⟩ := stationary_brownian_start_tested_mass_expansion
    P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ
  refine ⟨J, hJ, ?_⟩
  intro t ht ht1
  obtain ⟨hkernel, X, hX, _, _, _, _, hJX, _⟩ := hexp t ht
  refine ⟨hkernel, X, hX, ?_, hJX⟩
  exact (hbound Ω P W hW Z hZ BM hBM U hUm hU t ht ht1).2.2.1 X hX

private theorem unif_integrable_twelve_of_twenty_four
    {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (f : ι → α → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (B : ℝ)
    (hb : ∀ i, eLpNorm (f i) 24 μ ≤ ENNReal.ofReal B) :
    UnifIntegrable f 12 μ := by
  -- Hölder on a small measurable set turns an L24 bound into L12 uniform integrability.
  change Tendsto _ (𝓝 0) (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
      (c := ENNReal.ofReal B) ENNReal.ofReal_ne_top (by norm_num : (0 : ℝ) < 1 / 24))
    (fun _ => zero_le) ?_
  intro ε
  refine iSup_le fun i => iSup_le fun S => iSup_le fun hS => ?_
  have hr := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 12) (q := 24) (μ := μ.restrict S) (by norm_num)
    ((hf i).mono_measure Measure.restrict_le_self)
  norm_num only [ENNReal.toReal_ofNat,
    show (1 / (12 : ℝ) - 1 / 24) = 1 / 24 by norm_num] at hr
  rw [Measure.restrict_apply_univ] at hr
  exact hr.trans (mul_le_mul'
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb i))
    (ENNReal.rpow_le_rpow hS (by norm_num)))

/-- Physical solution sections are sequentially continuous in L12 on every
compact time-space window, including time zero; `SHE`, `lm:stat`, lane B
repair 1. Continuous sample paths give almost-everywhere convergence and
the accepted local 24th moments give uniform integrability. -/
theorem stationary_brownian_start_section_tendsto_twelve
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (T R : ℝ) (z : BrownianFuturePoint 0) (zn : ℕ → BrownianFuturePoint 0)
    (hzT : (z.1 : ℝ) ≤ T) (hnT : ∀ n, ((zn n).1 : ℝ) ≤ T)
    (hnR : ∀ n, |(zn n).2| ≤ R) (hzn : Tendsto zn atTop (𝓝 z)) :
    (∀ n, MemLp (fun p => brownianStartValue 0 (U p) (zn n).1 (zn n).1.2 (zn n).2)
      12 (P.prod BM)) ∧
    MemLp (fun p => brownianStartValue 0 (U p) z.1 z.1.2 z.2) 12 (P.prod BM) ∧
    Tendsto (fun n => eLpNorm (fun p =>
      brownianStartValue 0 (U p) (zn n).1 (zn n).1.2 (zn n).2 -
        brownianStartValue 0 (U p) z.1 z.1.2 z.2) 12 (P.prod BM)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hsection⟩ := stationary_brownian_start_section_norm_bound 24 T (by norm_num)
  let μ := P.prod BM
  let f := fun n (p : BrownianStartSample Ω) =>
    brownianStartValue 0 (U p) (zn n).1 (zn n).1.2 (zn n).2
  let g := fun p : BrownianStartSample Ω => brownianStartValue 0 (U p) z.1 z.1.2 z.2
  have hf (n : ℕ) : MemLp (f n) 24 μ := by
    simpa only [ENNReal.ofReal_ofNat] using
      (hsection Ω P W hW Z hZ BM hBM U hUm hU (zn n).1 (hnT n) (zn n).2).1
  have hg24 : MemLp g 24 μ := by
    simpa only [ENNReal.ofReal_ofNat] using
      (hsection Ω P W hW Z hZ BM hBM U hUm hU z.1 hzT z.2).1
  have hb (n : ℕ) : eLpNorm (f n) 24 μ ≤ ENNReal.ofReal (C * Real.exp (12 * R)) := by
    have hb := (hsection Ω P W hW Z hZ BM hBM U hUm hU (zn n).1 (hnT n) (zn n).2).2
    norm_num only [ENNReal.ofReal_ofNat,
      show (24 : ℝ) * |(zn n).2| / 2 = 12 * |(zn n).2| by ring] at hb
    exact hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hnR n) (by norm_num))) hC.le))
  have hui := unif_integrable_twelve_of_twenty_four μ f
    (fun n => (hf n).aestronglyMeasurable) _ hb
  have hf12 (n : ℕ) : MemLp (f n) 12 μ := (hf n).mono_exponent (by norm_num)
  have hg12 : MemLp g 12 μ := hg24.mono_exponent (by norm_num)
  refine ⟨hf12, hg12, ?_⟩
  apply tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 12)
    (by norm_num) (fun n => (hf n).aestronglyMeasurable) hg12 hui
  -- Evaluation on the original continuous carrier also covers the initial time.
  apply ae_of_all
  intro p
  have he : ∀ v : BrownianFuturePoint 0,
      brownianStartValue 0 (U p) v.1 v.1.2 v.2 = (U p).1 v := by
    intro v
    simp only [brownianStartValue, sub_zero, Subtype.eta]
  simp only [f, g, he]
  exact ((U p).1.continuous.tendsto z).comp hzn

local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩

/-- On each compact time-space window the physical sections have a
continuous L12-valued version, including the initial boundary; `SHE`,
`lm:stat`, lane B repair 1. This supplies the continuity needed for left-time
and spatial step approximation. -/
theorem stationary_brownian_start_section_continuous_twelve
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (T R : ℝ) :
    let S := {z : BrownianFuturePoint 0 | (z.1 : ℝ) ≤ T ∧ |z.2| ≤ R}
    ∃ V : S → Lp ℝ 12 (P.prod BM), Continuous V ∧
      ∀ z : S, (V z : BrownianStartSample Ω → ℝ) =ᵐ[P.prod BM]
        (fun p => brownianStartValue 0 (U p) z.1.1 z.1.1.2 z.1.2) := by
  intro S
  obtain ⟨_, _, hsection⟩ := stationary_brownian_start_section_norm_bound 12 T (by norm_num)
  have hmem (z : S) : MemLp
      (fun p => brownianStartValue 0 (U p) z.1.1 z.1.1.2 z.1.2) 12 (P.prod BM) := by
    simpa only [ENNReal.ofReal_ofNat] using
      (hsection Ω P W hW Z hZ BM hBM U hUm hU z.1.1 z.2.1 z.1.2).1
  let V : S → Lp ℝ 12 (P.prod BM) := fun z => (hmem z).toLp
    (fun p => brownianStartValue 0 (U p) z.1.1 z.1.1.2 z.1.2)
  have hV (z : S) : (V z : BrownianStartSample Ω → ℝ) =ᵐ[P.prod BM]
      (fun p => brownianStartValue 0 (U p) z.1.1 z.1.1.2 z.1.2) := (hmem z).coeFn_toLp
  refine ⟨V, continuous_iff_seqContinuous.mpr ?_, hV⟩
  intro zn z hzn
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => V (zn n)) (V z)).mpr
  have ht := (stationary_brownian_start_section_tendsto_twelve
    P W hW Z hZ BM hBM U hUm hU T R z.1 (fun n => (zn n).1)
    z.2.1 (fun n => (zn n).2.1) (fun n => (zn n).2.2)
    (continuous_subtype_val.tendsto z |>.comp hzn)).2.2
  refine ht.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [hV (zn n), hV z] with p hp hq
  exact (congrArg₂ (· - ·) hp hq).symm

end KPZErgodicity
