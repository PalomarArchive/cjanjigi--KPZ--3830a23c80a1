module

public import KPZErgodicity.Main.Green.StationaryMeanWalshEnvelope

@[expose] public section

/-! # Adapted elementary cells for the stationary tested Walsh integrand

Source: `SHE`, `lm:stat`, lane B repair 1. The mild version supplies the
left-endpoint coefficients; its common almost-everywhere equality with the
physical solution transfers the moment estimates and local L12 continuity.

The compact mesh approximation and the Walsh moment estimate are proved
in `StationaryMeanWalshMesh`, which imports this module.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZErgodicity

local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩

/-- The adapted mild version retains the physical section moments and
compact L12 continuity on the original Brownian product; `SHE`, `lm:stat`,
lane B repair 1. Adaptedness uses the exact initial filtration. -/
theorem stationary_brownian_start_adapted_sections_twelve
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p)) :
    let μ := P.prod BM
    let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
    let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
    ∃ V : ℝ → ℝ → BrownianStartSample Ω → ℝ,
      (∀ᵐ p ∂μ, ∀ (s : ℝ) (hs : 0 ≤ s) (y : ℝ),
        V s y p = brownianStartValue 0 (U p) s hs y) ∧
      (∀ (s : ℝ) (hs : 0 ≤ s) (y : ℝ), Measurable[G s hs] (V s y)) ∧
      (∀ (s : ℝ) (_hs : 0 ≤ s) (_hs1 : s ≤ 1) (y : ℝ), MemLp (V s y) 12 μ) ∧
      ∀ R : ℝ,
        let S := {z : BrownianFuturePoint 0 | (z.1 : ℝ) ≤ 1 ∧ |z.2| ≤ R}
        ∃ F : S → Lp ℝ 12 μ, Continuous F ∧
          ∀ z : S, (F z : BrownianStartSample Ω → ℝ) =ᵐ[μ] V z.1.1 z.1.2 := by
  intro μ X₀ G
  obtain ⟨_, _, V, _, hV0, hmild, hVU⟩ :=
    stationary_brownian_start_physical_mild P W hW Z hZ BM hBM U hU
  obtain ⟨_, _, hsection⟩ := stationary_brownian_start_section_norm_bound 12 1 (by norm_num)
  refine ⟨V, hVU, ?_, ?_, ?_⟩
  · -- At time zero, evaluation is measurable in the adjoined initial datum.
    intro s hs y
    rcases eq_or_lt_of_le hs with heq | hpos
    · subst s
      have h0 := (ContinuousMap.measurable_eval y).comp
        (stationary_brownian_start_initial_filtration P W hW BM).2.1
      have heq : V 0 y = fun p => X₀ p y := funext (hV0 y)
      rw [heq]
      exact h0
    · exact hmild.2.1 s hpos y
  · -- Each fixed mild section equals its physical section almost everywhere.
    intro s hs hs1 y
    have hm : MemLp (fun p => brownianStartValue 0 (U p) s hs y) 12 μ := by
      simpa only [ENNReal.ofReal_ofNat] using
        (hsection Ω P W hW Z hZ BM hBM U hUm hU ⟨s, hs⟩ hs1 y).1
    exact hm.ae_eq (hVU.mono (fun p hp => (hp s hs y).symm))
  · -- Transfer the continuous L12-valued physical sections without changing classes.
    intro R S
    obtain ⟨F, hF, hFU⟩ := stationary_brownian_start_section_continuous_twelve
      P W hW Z hZ BM hBM U hUm hU 1 R
    refine ⟨F, hF, ?_⟩
    intro z
    exact (hFU z).trans (hVU.mono (fun p hp => (hp z.1.1 z.1.1.2 z.1.2).symm))

/-- Left-endpoint samples of the tested causal kernel give registered
elementary cells and their finite sums on the original filtration;
`SHE`, `lm:stat`, lane B repair 1. The spatial cells need only be
measurable and of finite Lebesgue measure. -/
theorem stationary_brownian_start_tested_elementary_sums
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    let μ := P.prod BM
    let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
    let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
    ∃ V : ℝ → ℝ → BrownianStartSample Ω → ℝ,
      (∀ᵐ p ∂μ, ∀ (s : ℝ) (hs : 0 ≤ s) (y : ℝ),
        V s y p = brownianStartValue 0 (U p) s hs y) ∧
      ∀ (t : ℝ) (_ht1 : t ≤ 1) (n : ℕ) (l r y : Fin n → ℝ)
        (B : Fin n → Set ℝ) (_hl : ∀ i, 0 ≤ l i) (_hlr : ∀ i, l i < r i)
        (_hrt : ∀ i, r i < t) (_hB : ∀ i, MeasurableSet (B i))
        (_hBf : ∀ i, volume (B i) ≠ ∞),
        let c := fun i p => (∫ x, φ x * GreensCDRP.heat (t - l i) (x - y i)) * V (l i) (y i) p
        (∀ i, Integrable (fun x => φ x * GreensCDRP.heat (t - l i) (x - y i))) ∧
        (∀ i, Measurable[G (l i) (_hl i)] (c i) ∧ MemLp (c i) 12 μ) ∧
        ∃ E : Fin n → Lp ℝ 2 (μ.prod volume),
          (∀ i, E i ∈ GreensCDRP.walshElementaryIntegrands μ 0 G 12) ∧
          (∀ i, (E i : BrownianStartSample Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ.prod volume]
            fun z => c i z.1 * (Ioc (l i) (r i) ×ˢ B i).indicator (fun _ => (1 : ℝ)) z.2) ∧
          (∑ i, E i) ∈ Submodule.span ℝ (GreensCDRP.walshElementaryIntegrands μ 0 G 12) ∧
          (((∑ i, E i) : Lp ℝ 2 (μ.prod volume)) :
            BrownianStartSample Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ.prod volume]
            fun z => ∑ i, c i z.1 * (Ioc (l i) (r i) ×ˢ B i).indicator (fun _ => (1 : ℝ)) z.2 := by
  intro μ X₀ G
  obtain ⟨V, hVU, hVm, hVmem, _⟩ :=
    stationary_brownian_start_adapted_sections_twelve P W hW Z hZ BM hBM U hUm hU
  refine ⟨V, hVU, ?_⟩
  intro t ht1 n l r y B hl hlr hrt hB hBf c
  have hc (i : Fin n) : Measurable[G (l i) (hl i)] (c i) ∧ MemLp (c i) 12 μ := by
    exact ⟨(hVm (l i) (hl i) (y i)).const_mul _,
      (hVmem (l i) (hl i) ((hlr i).le.trans ((hrt i).le.trans ht1)) (y i)).const_mul _⟩
  have hc2 (i : Fin n) : MemLp (c i) 2 μ := (hc i).2.mono_exponent (by norm_num)
  have hcell (i : Fin n) := GreensCDRP.memLp_two_mul_indicator μ (c i) (hc2 i)
    (Ioc (l i) (r i) ×ˢ B i) (measurableSet_Ioc.prod (hB i))
    (GreensCDRP.volume_Ioc_prod_ne_top (l i) (r i) (hBf i))
  let E : Fin n → Lp ℝ 2 (μ.prod volume) := fun i => (hcell i).toLp _
  have hE (i : Fin n) : E i ∈ GreensCDRP.walshElementaryIntegrands μ 0 G 12 :=
    GreensCDRP.toLp_mem_walshElementarySet μ 0 G 12 (l i) (r i) (hl i)
      (B i) (c i) (measurableSet_Ioc.prod (hB i))
      (GreensCDRP.volume_Ioc_prod_ne_top (l i) (r i) (hBf i)) (hlr i)
      (hc i).1 (hc i).2 (hc2 i)
  refine ⟨fun i => StationaryMean.integrable_tested_heat_kernel φ a A ha hφ
    (t - l i) (y i) (sub_pos.mpr ((hlr i).trans (hrt i))), hc, E, hE,
    fun i => (hcell i).coeFn_toLp, ?_, ?_⟩
  · -- A finite mesh sum belongs to the actual registered elementary span.
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span (hE i)
  · -- Equality of representatives commutes with the finite sum.
    apply (Lp.coeFn_fun_finsetSum _ _).trans
    filter_upwards [ae_all_iff.mpr (fun i => (hcell i).coeFn_toLp)] with z hz
    exact Finset.sum_congr rfl (fun i _ => hz i)

/-- The deterministic tested heat coefficient is jointly continuous away
from its zero-variance boundary, with the defining heat integral integrable;
`SHE`, `lm:stat`, lane B repair 1. -/
theorem StationaryMean.tested_heat_continuous
    (φ : C(ℝ, ℝ)) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    (∀ (h : Ioi (0 : ℝ)) (y : ℝ),
      Integrable (fun x => φ x * GreensCDRP.heat h (x - y))) ∧
    Continuous (fun z : Ioi (0 : ℝ) × ℝ =>
      ∫ x, φ x * GreensCDRP.heat z.1 (x - z.2)) := by
  have hA : 0 ≤ A := by
    simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using
      (abs_nonneg (φ 0)).trans (hφ 0)
  have hb (x : ℝ) : ‖φ x‖ ≤ A := by
    rw [Real.norm_eq_abs]
    exact (hφ x).trans (mul_le_of_le_one_right hA
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ha.le) (abs_nonneg x))))
  have hmap (h y : ℝ) (hh : 0 ≤ h) : (gaussianReal 0 1).map
      (fun u : ℝ => y + Real.sqrt h * u) =
        gaussianReal y (NNReal.mk h hh) := by
    rw [show (fun u : ℝ => y + Real.sqrt h * u) =
      (fun u : ℝ => y + u) ∘ (fun u : ℝ => Real.sqrt h * u) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      mul_zero, mul_one, gaussianReal_map_const_add, zero_add]
    congr 1
    exact Subtype.ext (Real.sq_sqrt hh)
  have he (h y : ℝ) (hh : 0 < h) :
      (∫ x, φ x * GreensCDRP.heat h (x - y)) =
        ∫ u : ℝ, φ (y + Real.sqrt h * u) ∂gaussianReal 0 1 := by
    have hi : Integrable (fun x => φ x)
        (gaussianReal y (NNReal.mk h hh.le)) :=
      (integrable_const A).mono' φ.continuous.aestronglyMeasurable (ae_of_all _ hb)
    calc
      _ = ∫ x, φ x ∂gaussianReal y (NNReal.mk h hh.le) := by
        rw [integral_gaussian_eq_heat h hh y _ hi]
        exact integral_congr_ae (ae_of_all _ fun x => by
          dsimp only
          rw [GreensCDRP.heat_sub_comm, mul_comm])
      _ = _ := by
        rw [← hmap h y hh.le]
        exact integral_map (by fun_prop) φ.continuous.aestronglyMeasurable
  refine ⟨fun h y => integrable_tested_heat_kernel φ a A ha hφ h y h.2, ?_⟩
  -- A single standard Gaussian couples all positive heat variances and centres.
  have he' (z : Ioi (0 : ℝ) × ℝ) := he z.1 z.2 z.1.2
  simp_rw [he']
  exact continuous_of_dominated
    (fun z => (by fun_prop : Continuous
      (fun u : ℝ => φ (z.2 + Real.sqrt z.1 * u))).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun u => hb _)
    (integrable_const A) (ae_of_all _ fun u => by fun_prop)

/-- On a compact rectangle below the terminal time the tested physical
sections define a continuous L12-valued function; `SHE`, `lm:stat`, lane B
repair 1. This is the product of the deterministic heat coefficient and
the physical section class. -/
theorem stationary_brownian_start_tested_section_continuous_twelve
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) (t u R : ℝ) (hut : u < t) :
    let S := {z : BrownianFuturePoint 0 | (z.1 : ℝ) ≤ u ∧ |z.2| ≤ R}
    ∃ H : S → Lp ℝ 12 (P.prod BM), Continuous H ∧
      ∀ z : S,
        Integrable (fun x => φ x * GreensCDRP.heat (t - z.1.1) (x - z.1.2)) ∧
        (H z : BrownianStartSample Ω → ℝ) =ᵐ[P.prod BM] fun p =>
          (∫ x, φ x * GreensCDRP.heat (t - z.1.1) (x - z.1.2)) *
            brownianStartValue 0 (U p) z.1.1 z.1.1.2 z.1.2 := by
  intro S
  obtain ⟨F, hF, hFU⟩ := stationary_brownian_start_section_continuous_twelve
    P W hW Z hZ BM hBM U hUm hU u R
  have hh (z : S) : 0 < t - (z.1.1 : ℝ) := sub_pos.mpr (z.2.1.trans_lt hut)
  let ι : S → Ioi (0 : ℝ) × ℝ := fun z => (⟨t - z.1.1, hh z⟩, z.1.2)
  have hι : Continuous ι := by dsimp only [ι]; fun_prop
  have hheat := StationaryMean.tested_heat_continuous φ a A ha hφ
  let c : S → ℝ := fun z => ∫ x, φ x * GreensCDRP.heat (t - z.1.1) (x - z.1.2)
  have hc : Continuous c := hheat.2.comp hι
  refine ⟨fun z => c z • F z, hc.smul hF, ?_⟩
  intro z
  refine ⟨StationaryMean.integrable_tested_heat_kernel φ a A ha hφ
    (t - z.1.1) z.1.2 (hh z), ?_⟩
  filter_upwards [Lp.coeFn_smul (c z) (F z), hFU z] with p hp hq
  exact hp.trans (congrArg (fun v : ℝ => c z * v) hq)

/-- Removing thin initial and terminal strips and a spatial tail preserves
a causal integrand in the mixed L12 norm; `SHE`, `lm:stat`, lane B repair 1.
The finite majorant is the integrand's squared mixed norm itself. -/
theorem StationaryMean.walsh_compact_cutoff_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (X : Lp ℝ 2 (μ.prod volume)) (t : ℝ)
    (f : Ω × (ℝ × ℝ) → ℝ)
    (hX : (X : Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ.prod volume] f)
    (hzero : ∀ z, z.2.1 ∉ Ioo 0 t → f z = 0)
    (hfin : GreensCDRP.walshMNormSq μ 12 X ≠ ∞) :
    let S := fun n : ℕ => Ioc (1 / ((n : ℝ) + 1)) (t - 1 / ((n : ℝ) + 1)) ×ˢ
      Icc (-(n : ℝ)) (n : ℝ)
    ∃ Y : ℕ → Lp ℝ 2 (μ.prod volume),
      (∀ n, (Y n : Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ.prod volume]
        fun z => (S n).indicator (fun q => f (z.1, q)) z.2) ∧
      Tendsto (fun n => GreensCDRP.walshMNormSq μ 12 (Y n - X)) atTop (𝓝 0) := by
  intro S
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_Ioc.prod measurableSet_Icc
  have hm (n : ℕ) : MemLp
      (fun z : Ω × (ℝ × ℝ) => (S n).indicator
        (fun q => (X : Ω × (ℝ × ℝ) → ℝ) (z.1, q)) z.2) 2 (μ.prod volume) := by
    have he : ((Prod.snd ⁻¹' S n).indicator (X : Ω × (ℝ × ℝ) → ℝ)) =
        fun z => (S n).indicator (fun q => (X : Ω × (ℝ × ℝ) → ℝ) (z.1, q)) z.2 := by
      funext z
      by_cases hz : z.2 ∈ S n
      · simp only [Set.indicator_of_mem hz,
          Set.indicator_of_mem (show z ∈ Prod.snd ⁻¹' S n from hz), Prod.mk.eta]
      · simp only [Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (show z ∉ Prod.snd ⁻¹' S n from hz)]
    rw [← he]
    exact (Lp.memLp X).indicator ((hS n).preimage measurable_snd)
  let Y : ℕ → Lp ℝ 2 (μ.prod volume) := fun n => (hm n).toLp _
  let N : ℝ × ℝ → ℝ≥0∞ := fun q =>
    eLpNorm (fun p => (X : Ω × (ℝ × ℝ) → ℝ) (p, q)) 12 μ ^ 2
  have hN : Measurable N :=
    (GreensCDRP.measurable_eLpNorm_walshSection μ (by norm_num : (12 : ℝ≥0∞) ≠ ∞) X).pow_const 2
  have herr (n : ℕ) : GreensCDRP.walshMNormSq μ 12 (Y n - X) =
      ∫⁻ q, (S n)ᶜ.indicator N q := by
    have he : ((Y n - X : Lp ℝ 2 (μ.prod volume)) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[μ.prod volume] fun z =>
          (S n).indicator (fun q => (X : Ω × (ℝ × ℝ) → ℝ) (z.1, q)) z.2 - X z :=
      (Lp.coeFn_sub (Y n) X).trans ((hm n).coeFn_toLp.sub (EventuallyEq.rfl))
    rw [GreensCDRP.walshMNormSq_congr_ae μ 12 (Y n - X) _ he]
    apply lintegral_congr
    intro q
    by_cases hq : q ∈ S n
    · simp only [Set.indicator_of_mem hq, sub_self, eLpNorm_fun_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mem_compl_iff,
        hq, not_true_eq_false, Set.indicator_of_notMem, N]
    · simp only [Set.indicator_of_notMem hq, zero_sub,
        Set.indicator_of_mem (show q ∈ (S n)ᶜ from hq), N]
      exact congrArg (fun v : ℝ≥0∞ => v ^ 2)
        (eLpNorm_neg (fun p => (X : Ω × (ℝ × ℝ) → ℝ) (p, q)) 12 μ)
  refine ⟨Y, ?_, ?_⟩
  · intro n
    apply (hm n).coeFn_toLp.trans
    filter_upwards [hX] with z hz
    by_cases hq : z.2 ∈ S n
    · simp only [Set.indicator_of_mem hq, hz]
    · simp only [Set.indicator_of_notMem hq]
  · -- Causality kills the complement of the open time interval sectionwise.
    have hsec := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
        (ν := μ)).quasiMeasurePreserving.ae hX)
    have hlim : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
        Tendsto (fun n => (S n)ᶜ.indicator N q) atTop (𝓝 0) := by
      filter_upwards [hsec] with q hq
      by_cases hs : q.1 ∈ Ioo 0 t
      · have hd : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hspace : ∀ᶠ n : ℕ in atTop, |q.2| ≤ (n : ℝ) :=
          tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |q.2|)
        apply tendsto_const_nhds.congr'
        filter_upwards [hd.eventually (gt_mem_nhds hs.1),
          hd.eventually (gt_mem_nhds (sub_pos.mpr hs.2)), hspace] with n hn0 hnt hny
        have hn : q ∈ S n := ⟨⟨hn0, by linarith only [hnt]⟩, abs_le.mp hny⟩
        exact (Set.indicator_of_notMem (show q ∉ (S n)ᶜ from not_not.mpr hn) _).symm
      · have hn : N q = 0 := by
          have he : (fun p => (X : Ω × (ℝ × ℝ) → ℝ) (p, q)) =ᵐ[μ] fun _ => 0 := by
            filter_upwards [hq] with p hp
            exact hp.trans (hzero (p, q) hs)
          dsimp only [N]
          rw [eLpNorm_congr_ae he, eLpNorm_fun_zero, zero_pow (by decide)]
        apply tendsto_const_nhds.congr'
        exact Eventually.of_forall fun n => by
          change 0 = (S n)ᶜ.indicator N q
          by_cases hq' : q ∈ (S n)ᶜ
          · rw [Set.indicator_of_mem hq', hn]
          · rw [Set.indicator_of_notMem hq']
    have ht := tendsto_lintegral_filter_of_dominated_convergence N
      (F := fun n => (S n)ᶜ.indicator N) (f := fun _ => 0)
      (Eventually.of_forall fun n => hN.indicator (hS n).compl)
      (Eventually.of_forall fun n => ae_of_all _ fun q => by
        by_cases hq : q ∈ (S n)ᶜ
        · exact le_of_eq (Set.indicator_of_mem hq _)
        · rw [Set.indicator_of_notMem hq]
          exact zero_le)
      hfin hlim
    simpa only [herr, lintegral_zero] using ht

/-- The open and half-open time cells have the same product-measure
representative, so their L2 classes agree; `SHE`, `lm:stat`, lane B repair 1. -/
theorem StationaryMean.walsh_cell_boundary_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (c : Ω → ℝ) (a b : ℝ) (B : Set ℝ) :
    (fun z : Ω × (ℝ × ℝ) =>
      c z.1 * (Ioo a b ×ˢ B).indicator (fun _ => (1 : ℝ)) z.2) =ᵐ[μ.prod volume]
    (fun z : Ω × (ℝ × ℝ) =>
      c z.1 * (Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) z.2) := by
  have htime : Ioo a b =ᵐ[(volume : Measure ℝ)] Ioc a b := Ioo_ae_eq_Ioc
  have hcell : Ioo a b ×ˢ B =ᵐ[(volume : Measure (ℝ × ℝ))] Ioc a b ×ˢ B := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq htime EventuallyEq.rfl
  have hp := (Measure.quasiMeasurePreserving_snd
    (μ := μ) (ν := (volume : Measure (ℝ × ℝ)))).ae hcell
  filter_upwards [hp] with z hz
  by_cases ho : z.2 ∈ Ioo a b ×ˢ B
  · have hc : z.2 ∈ Ioc a b ×ˢ B := hz ▸ ho
    rw [Set.indicator_of_mem ho, Set.indicator_of_mem hc]
  · have hc : z.2 ∉ Ioc a b ×ˢ B := hz ▸ ho
    rw [Set.indicator_of_notMem ho, Set.indicator_of_notMem hc]

/-- The same tested Walsh class from the mass expansion admits compact
cutoffs converging in the mixed L12 norm on the original probability
space; `SHE`, `lm:stat`, lane B repair 1. The envelope supplies finiteness,
and no approximation sequence is assumed. -/
theorem stationary_brownian_start_tested_walsh_cutoffs
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    let μ := P.prod BM
    let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
    let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
    let K := fun q : BrownianStartSample Ω × (ℝ × ℝ) =>
      if hs : q.2.1 ∈ Ioo 0 t then
        (∫ x, φ x * GreensCDRP.heat (t - q.2.1) (x - q.2.2)) *
          brownianStartValue 0 (U q.1) q.2.1 hs.1.le q.2.2 else 0
    (∀ s y : ℝ, s ∈ Ioo 0 t →
      Integrable (fun x => φ x * GreensCDRP.heat (t - s) (x - y))) ∧
    ∀ X : GreensCDRP.walshDomain μ 0 G,
      ((X : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[μ.prod volume] K →
      ∃ Y : ℕ → Lp ℝ 2 (μ.prod volume),
        (∀ n, (Y n : BrownianStartSample Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ.prod volume]
          fun z => (Ioc (1 / ((n : ℝ) + 1)) (t - 1 / ((n : ℝ) + 1)) ×ˢ
            Icc (-(n : ℝ)) (n : ℝ)).indicator (fun q => K (z.1, q)) z.2) ∧
        Tendsto (fun n => GreensCDRP.walshMNormSq μ 12
          (Y n - (X : Lp ℝ 2 (μ.prod volume)))) atTop (𝓝 0) := by
  intro μ X₀ G K
  obtain ⟨D, _, _, henv⟩ :=
    stationary_brownian_start_tested_walsh_envelope φ hφpos a A ha hφ
  have he := henv Ω P W hW Z hZ BM hBM U hUm hU t ht ht1
  refine ⟨he.1, ?_⟩
  intro X hX
  have hfin : GreensCDRP.walshMNormSq μ 12 X ≠ ∞ :=
    ne_of_lt ((he.2.2.1 X hX).trans_lt (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  exact StationaryMean.walsh_compact_cutoff_tendsto μ X t K hX
    (fun z hz => dite_eq_right hz) hfin

end KPZErgodicity
