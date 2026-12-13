module

public import PathLaws.Brownian.FeynmanKacStoppedProductAux

/-! # Coordinate martingales before the Feynman–Kac exponential test

The product rule cancels the drift in the density times a corrected
coordinate, and Bayes transfers the resulting true martingale; [BI-4.5].
-/

@[expose] public section
namespace PathLaws
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- A corrected coordinate has constant Brownian coefficients and drift
minus its specified coordinate of `U`. This is the coordinate Itô step
preceding the product calculation in [BI-4.5]. -/
theorem driftCorrectedProcess_coordinate_integrals
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B P)
    (U : Ω → C(Iic T, EuclideanSpace ℝ ι))
    (hU : ∀ u, Measurable[ℱ u.1] (fun w => U w u)) (i : ι) :
    ∃ J : ι → Iic T → Ω → ℝ,
      (∀ k, IsLocalBrownianIntegral hB k (fun _ _ => if i = k then 1 else 0) (J k)) ∧
      ∀ᵐ w ∂P, Integrable (fun u => -U w u i) (occupationTimeMeasure T) ∧
        ∀ s t : Iic T, s ≤ t →
          driftCorrectedProcess B U t w i - driftCorrectedProcess B U s w i =
            (∑ k, (J k t w - J k s w)) +
              ∫ u in Ioc s t, -U w u i ∂occupationTimeMeasure T := by
  let l : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  let F := C12Function.ofSpatial T l l.contDiff
  let A := fun u w => -(∫ v in Iic u, U w v ∂occupationTimeMeasure T)
  have hAa u : Measurable[ℱ u.1] (A u) :=
    (measurable_time_integral_of_continuous_adapted U hU u).neg
  have hstate u w : B u w + A u w = driftCorrectedProcess B U u w := by
    rw [driftCorrectedProcess, sub_eq_add_neg]
    rfl
  have hgrad u z : F.gradient u z = l := l.fderiv
  have hgen u z : F.generator 1 u z = 0 := by
    change 0 + (1 / 2 : ℝ) * ∑ k, ∑ j, (1 : Matrix ι ι ℝ) k j *
      fderiv ℝ (fderiv ℝ l) z (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) = 0
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [show fderiv ℝ l = fun _ => l from funext fun z => l.fderiv]
    simp only [fderiv_const_apply, zero_apply, Finset.sum_const_zero, mul_zero, add_zero]
  obtain ⟨J, hJ, hformula⟩ := ito_formula_provider hB A
    (integratedDrift_finiteVariation U hU) hAa F
  refine ⟨J, ?_, ?_⟩
  · intro k
    simpa only [hgrad, l, PiLp.proj_apply, PiLp.single_apply] using hJ k
  filter_upwards [hformula] with w hw
  obtain ⟨hv, _, _, he⟩ := hw
  have hg : Integrable (fun v => -U w v) (occupationTimeMeasure T) :=
    ((U w).continuous.neg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpath : (fun u => ∫ v in Iic u, -U w v ∂occupationTimeMeasure T) =
      (fun u => A u w) := funext fun u => integral_neg _
  have hv' := boundedVariation_time_cumulative_of_integrable (fun v => -U w v) hg
  have hp : (⟨_, hv'⟩ : {H : Iic T → EuclideanSpace ℝ ι // BoundedVariationOn H univ}) =
      ⟨_, hv⟩ := Subtype.ext hpath
  have hvec : hv'.vectorMeasure = hv.vectorMeasure :=
    congrArg (fun p : {H : Iic T → EuclideanSpace ℝ ι // BoundedVariationOn H univ} => p.2.vectorMeasure) hp
  refine ⟨((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (U w).continuous).neg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_⟩
  intro s t hst
  have hs := stieltjes_time_cumulative_on (fun v => -U w v) hg hv'
    (fun _ => l) continuous_const (Ioc s t) measurableSet_Ioc
  rw [hvec] at hs
  have hh := he s t hst
  simp only [hgrad, hgen, integral_zero, add_zero] at hh
  rw [hs] at hh
  simpa only [F, C12Function.ofSpatial, hstate, l, PiLp.proj_apply,
    PiLp.neg_apply] using hh

/-- The density times a corrected coordinate is a true reference
martingale. The squared product coefficients are checked before applying
the integral-process product rule, whose covariation cancels the drift;
this is the preliminary product calculation in [BI-4.5]. -/
theorem density_coordinate_martingale
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B P)
    (L : Iic T → Ω → ℝ) (hLa : ∀ u, Measurable[ℱ u.1] (L u))
    (hLpos : ∀ᵐ w ∂P, ∀ u, 0 < L u w)
    (U : Ω → C(Iic T, EuclideanSpace ℝ ι))
    (hUa : ∀ u, Measurable[ℱ u.1] (fun w => U w u))
    (f : ι → elementaryIntegralDomain ℱ T P)
    (hf : ∀ k, ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
      (f k).1 z = L ⟨z.1, hz⟩ z.2 * U z.2 ⟨z.1, hz⟩ k)
    (I : ι → Iic T → Ω → ℝ)
    (hI : ∀ k, IsContinuousBrownianIntegral hB k (f k) (I k))
    (hLrep : ∀ᵐ w ∂P, ∀ u, L u w = 1 + ∑ k, I k u w)
    (i : ι)
    (hproduct : ∀ k, Integrable (fun z : ℝ≥0 × Ω => if hz : z.1 ≤ T then
      (driftCorrectedProcess B U ⟨z.1, hz⟩ z.2 i *
        (L ⟨z.1, hz⟩ z.2 * U z.2 ⟨z.1, hz⟩ k)) ^ 2 else 0)
      (timeProbabilityMeasure T P)) :
    Martingale (fun u w => L u w * driftCorrectedProcess B U u w i)
      (finiteHorizonFiltration ℱ T) P ∧
    Martingale (fun u w => driftCorrectedProcess B U u w i)
      (finiteHorizonFiltration ℱ T)
      (P.withDensity (fun w => ENNReal.ofReal (L ⟨T, le_rfl⟩ w))) := by
  classical
  let := hB.probability
  let Y := fun u w => driftCorrectedProcess B U u w i
  let H := fun k u w => L u w * U w u k
  let K := fun (k : ι) (_ : Iic T) (_ : Ω) => if i = k then (1 : ℝ) else 0
  let D := fun u w => -U w u i
  have hL := explicitDensity_true_martingale_provider hB L hLa hLpos f I hI hLrep
  have hLc : ∀ᵐ w ∂P, Continuous (fun u => L u w) := by
    filter_upwards [hLrep, ae_all_iff.mpr (fun k => (hI k).2.1)] with w he hc
    exact (continuous_const.add (continuous_finsetSum _ (fun k _ => hc k))).congr
      (fun u => (he u).symm)
  have hYa u : Measurable[ℱ u.1] (Y u) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (driftCorrectedProcess_measurable B hB.adapted U hUa u)
  have hYc : ∀ᵐ w ∂P, Continuous (fun u => Y u w) :=
    (driftCorrectedProcess_continuous B hB.continuous U).mono
      (fun _ hc => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hc)
  have hHa k u : Measurable[ℱ u.1] (H k u) :=
    (hLa u).mul ((EuclideanSpace.proj (𝕜 := ℝ) k).measurable.comp (hUa u))
  have hHc k : ∀ᵐ w ∂P, Continuous (fun u => H k u w) :=
    hLc.mono (fun w hc => hc.mul ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (U w).continuous))
  obtain ⟨J, hJlocal, hYe⟩ := driftCorrectedProcess_coordinate_integrals hB U hUa i
  have hKb k : ∀ᵐ w ∂P, ∀ u, |K k u w| ≤ 1 :=
    Eventually.of_forall fun _ _ => by dsimp only [K]; split <;> norm_num
  choose g hg hJ _ using fun k => (hJlocal k).of_integrable_sq_provider
    (fun _ => measurable_const) (Eventually.of_forall fun _ => continuous_const)
    (integrable_sq_of_bounded_continuous_adapted (ℱ := ℱ) (K k) (fun _ => measurable_const)
      (Eventually.of_forall fun _ => continuous_const) 1 zero_le_one (hKb k))
  have hPa k u : Measurable[ℱ u.1] (fun w => Y u w * H k u w) := (hYa u).mul (hHa k u)
  have hPc k : ∀ᵐ w ∂P, Continuous (fun u => Y u w * H k u w) :=
    (hYc.and (hHc k)).mono (fun _ hc => hc.1.mul hc.2)
  choose JP hPlocal using fun k => exists_localBrownianIntegral_of_continuous_adapted_provider hB k
    (fun u w => Y u w * H k u w) (hPa k) (hPc k)
  choose fp hfp hP _ using fun k => (hPlocal k).of_integrable_sq_provider (hPa k) (hPc k) (hproduct k)
  -- The other product coefficient is bounded by the square-integrable density.
  let LG := fun z : ℝ≥0 × Ω => if hz : z.1 ≤ T then L ⟨z.1, hz⟩ z.2 else 0
  have hLG : MemLp LG 2 (timeProbabilityMeasure T P) := by
    apply (memLp_two_iff_integrable_sq
      (aestronglyMeasurable_finiteHorizon_extension L hLa hLc)).mpr
    exact (martingale_integrable_sq_time hL.1 hLc ((hL.2.2.1 ⟨T, le_rfl⟩).1)).congr
      (Eventually.of_forall fun z => by dsimp only [LG]; split <;> simp only [zero_pow two_ne_zero])
  have hQa k u : Measurable[ℱ u.1] (fun w => L u w * K k u w) := (hLa u).mul measurable_const
  have hQc k : ∀ᵐ w ∂P, Continuous (fun u => L u w * K k u w) :=
    hLc.mono (fun _ hc => hc.mul continuous_const)
  have hQsq k := integrable_sq_of_continuous_adapted_dominated (fun u w => L u w * K k u w)
    (hQa k) (hQc k) (hLG.toLp LG) 1 zero_le_one (by
      filter_upwards [hLG.coeFn_toLp] with z he hz
      have he' : hLG.toLp LG z = L ⟨z.1, hz⟩ z.2 := by simpa only [LG, dite_eq_left hz] using he
      rw [he', one_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (by dsimp only [K]; split <;> norm_num))
  choose JQ hQlocal using fun k => exists_localBrownianIntegral_of_continuous_adapted_provider hB k
    (fun u w => L u w * K k u w) (hQa k) (hQc k)
  choose fq hfq hQ using fun k => (hQlocal k).of_integrable_sq_provider (hQa k) (hQc k) (hQsq k)
  have hMe : ∀ᵐ w ∂P, ∀ s t : Iic T, s ≤ t → L t w - L s w = ∑ k, (I k t w - I k s w) := by
    filter_upwards [hLrep] with w he s t _
    rw [he s, he t, Finset.sum_sub_distrib]
    ring
  have hDc : ∀ᵐ w ∂P, Continuous (fun u => D u w) :=
    Eventually.of_forall fun w => ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (U w).continuous).neg
  have hcancel : ∀ᵐ w ∂P, ∀ u, L u w * D u w +
      ∑ k, ∑ j, (1 : Matrix ι ι ℝ) k j * (H k u w * K j u w) = 0 := by
    exact Eventually.of_forall fun w u => by
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, H, K, D, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', mul_neg, neg_add_cancel]
  have hrep := density_product_representation_of_ito hB L Y hLa hYa hLc H K hHa
    (fun _ _ => measurable_const) hHc (fun _ => Eventually.of_forall fun _ => continuous_const)
    f g fp fq I J JP JQ hI hJ hP (fun k => (hQ k).1) hf hg hfp hfq hYc D hMe hYe hDc hcancel
  -- The product consists of true L² integral martingales with zero initial value.
  have hsum (S : Finset ι) : Martingale (fun u w => ∑ k ∈ S, (JP k u w + JQ k u w))
      (finiteHorizonFiltration ℱ T) P := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using martingale_const (finiteHorizonFiltration ℱ T) P (0 : ℝ)
    | @insert k S hk hs =>
      simpa only [Finset.sum_insert hk, Pi.add_def] using
        ((hP k).martingale_provider.1.add (hQ k).1.martingale_provider.1).add hs
  have hzero : ∀ᵐ w ∂P, Y ⟨0, T.2⟩ w = 0 := by
    filter_upwards [hB.zero] with w hw
    change driftCorrectedProcess B U ⟨0, T.2⟩ w i = 0
    rw [driftCorrectedProcess_zero, hw]
    rfl
  have hm : Martingale (fun u w => L u w * Y u w) (finiteHorizonFiltration ℱ T) P := by
    apply (hsum Finset.univ).congr (fun u => ((hLa u).mul (hYa u)).stronglyMeasurable)
    intro u
    filter_upwards [hrep u, hzero] with w he hz
    rw [hz, mul_zero, zero_add, ← Finset.sum_add_distrib] at he
    exact he.symm
  refine ⟨hm, ?_⟩
  simpa only [smul_eq_mul] using
    (martingale_withDensity_of_density_smul_provider ℱ T (L ⟨T, le_rfl⟩)
      (hL.1.integrable _) (hLpos.mono (fun _ h => h ⟨T, le_rfl⟩)) (hL.2.2.1 _).2.2.1
      L (fun u => (hL.2.2.1 u).2.2.2) Y (fun u => (hYa u).stronglyMeasurable) hm).1

/-- The Feynman–Kac density times a corrected coordinate and a drift
coordinate has a square-integrable time coefficient. The spatial envelope
and every exponential moment of the Brownian prefix maximum provide the
true-martingale bound used before the exponential test; [BI-4.5]. -/
theorem feynmanKac_coordinate_product_integrable_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0} (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (x : EuclideanSpace ℝ ι) (L : Iic T → (ι → C(ℝ≥0, ℝ)) → ℝ)
    (hLa : ∀ u, Measurable[ℱ u.1] (L u))
    (hLc : ∀ᵐ w ∂μ, Continuous (fun u => L u w))
    (hL : ∀ u w, L u w =
      Real.exp (∫ v : Iic u.1, D.potential (x + brownianVectorEval v.1 w)
        ∂occupationTimeMeasure u.1) *
      (feynmanKac μ D (T - u.1) (x + brownianVectorEval u.1 w)).toReal /
        (feynmanKac μ D T x).toReal)
    (U : (ι → C(ℝ≥0, ℝ)) → C(Iic T, EuclideanSpace ℝ ι))
    (hUa : ∀ u, Measurable[ℱ u.1] (fun w => U w u))
    (C : ℝ) (hC : 0 ≤ C) (hUb : ∀ u w i, |U w u i| ≤ C) (i k : ι) :
    (∀ (u : Iic T) w, Integrable
      (fun v : Iic u.1 => D.potential (x + brownianVectorEval v.1 w))
      (occupationTimeMeasure u.1)) ∧
    Integrable (fun z : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) => if hz : z.1 ≤ T then
      (driftCorrectedProcess (fun u w => brownianVectorEval u.1 w) U ⟨z.1, hz⟩ z.2 i *
        (L ⟨z.1, hz⟩ z.2 * U z.2 ⟨z.1, hz⟩ k)) ^ 2 else 0)
      (timeProbabilityMeasure T μ) := by
  -- Record the integrability of each potential integral displayed in the density formula.
  refine ⟨fun u w => feynmanKac_time_integrable_provider D u.1 x w, ?_⟩
  let := hB.probability
  let R := fun w : ι → C(ℝ≥0, ℝ) => ‖FeynmanKacRegularityAux.vectorPathOn T w‖
  let B := fun u : Iic T => fun w : ι → C(ℝ≥0, ℝ) => brownianVectorEval u.1 w
  obtain ⟨A, a, hA, ha, hgrowth⟩ := FeynmanKacRegularityInternal.feynmanKac_norm_growth D hB
  have hZ : 0 < (feynmanKac μ D T x).toReal := by
    have hp := feynmanKac_integrable_pos_provider μ ℱ T D hB T le_rfl x
    exact ENNReal.toReal_pos hp.2.2.1.ne' hp.2.2.2.1
  let cL := Real.exp ((T : ℝ) * D.derivativeBound) * A * Real.exp (a * ‖x‖) /
    (feynmanKac μ D T x).toReal
  have hcL : 0 ≤ cL := by dsimp only [cL]; positivity
  have hLb u w : |L u w| ≤ cL * Real.exp (a * R w) := by
    have hh := hgrowth (T - u.1) tsub_le_self (x + B u w)
    have hp : |(feynmanKac μ D (T - u.1) (x + B u w)).toReal| ≤
        A * Real.exp (a * ‖x + B u w‖) :=
      (le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg _)).trans
        ((le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg _)).trans hh)
    have hn : ‖x + B u w‖ ≤ ‖x‖ + R w :=
      (norm_add_le _ _).trans (add_le_add le_rfl
        ((FeynmanKacRegularityAux.vectorPathOn T w).norm_coe_le_norm u))
    rw [hL, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hZ]
    calc
      _ ≤ (Real.exp ((T : ℝ) * D.derivativeBound) *
          (A * Real.exp (a * (‖x‖ + R w)))) / (feynmanKac μ D T x).toReal := by
        apply div_le_div_of_nonneg_right _ hZ.le
        exact mul_le_mul
          (FeynmanKacRegularityAux.exp_potential_integral_le D.potential D.derivativeBound
            D.derivativeBound.2 D.potential_bound T u.1 u.2 x w).2
          (hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hn ha)) hA.le)) (abs_nonneg _) (Real.exp_nonneg _)
      _ = _ := by dsimp only [cL]; rw [mul_add, Real.exp_add]; ring
  -- The finite-variation correction costs at most T times the bounded drift.
  have hβb u w : |driftCorrectedProcess B U u w i| ≤
      (1 + (T : ℝ) * C) * Real.exp (R w) := by
    have hi : Integrable (fun v : Iic T => U w v)
        ((occupationTimeMeasure T).restrict (Iic u)) :=
      ((U w).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict
    have he := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi
    have htime : (occupationTimeMeasure T).real (Iic u) ≤ T := by
      rw [← FeynmanKacRegularityAux.occupationTimeMeasure_real_univ T]
      exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
    have hint : |(∫ v in Iic u, U w v ∂occupationTimeMeasure T) i| ≤ (T : ℝ) * C := by
      rw [← show (∫ v in Iic u, U w v i ∂occupationTimeMeasure T) =
        (∫ v in Iic u, U w v ∂occupationTimeMeasure T) i from he, ← Real.norm_eq_abs]
      exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
        (fun v _ => by simpa only [Real.norm_eq_abs] using hUb v w i)).trans
        ((mul_le_mul_of_nonneg_left htime hC).trans_eq (mul_comm _ _))
    have hBbound : |B u w i| ≤ R w := by
      exact (show |B u w i| ≤ ‖B u w‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (B u w) i).trans
        ((FeynmanKacRegularityAux.vectorPathOn T w).norm_coe_le_norm u)
    have hR : 0 ≤ R w := norm_nonneg _
    have hRe : R w ≤ Real.exp (R w) := (Real.add_one_le_exp (R w)).trans' (le_add_of_nonneg_right zero_le_one)
    have h1e : 1 ≤ Real.exp (R w) := Real.one_le_exp_iff.mpr hR
    calc
      _ ≤ R w + (T : ℝ) * C := (abs_sub _ _).trans (add_le_add hBbound hint)
      _ ≤ Real.exp (R w) + ((T : ℝ) * C) * Real.exp (R w) :=
        add_le_add hRe (le_mul_of_one_le_right (mul_nonneg T.2 hC) h1e)
      _ = _ := by ring
  let c := (1 + (T : ℝ) * C) * cL * C
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by positivity) hcL) hC
  have hb u w : |driftCorrectedProcess B U u w i * (L u w * U w u k)| ≤
      c * Real.exp ((a + 1) * R w) := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ ((1 + (T : ℝ) * C) * Real.exp (R w)) *
          ((cL * Real.exp (a * R w)) * C) :=
        mul_le_mul (hβb u w) (mul_le_mul (hLb u w) (hUb u w k)
          (abs_nonneg _) (mul_nonneg hcL (Real.exp_nonneg _)))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = _ := by
        dsimp only [c]
        rw [show (a + 1) * R w = a * R w + R w by ring, Real.exp_add]
        ring
  let Y := fun u w => driftCorrectedProcess B U u w i * (L u w * U w u k)
  have hYa u : Measurable[ℱ u.1] (Y u) :=
    (((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable).comp
      (driftCorrectedProcess_measurable B hB.adapted U hUa u)).mul
      ((hLa u).mul (((PiLp.continuous_apply 2 (fun _ : ι => ℝ) k).measurable).comp (hUa u)))
  have hYc : ∀ᵐ w ∂μ, Continuous (fun u => Y u w) := by
    filter_upwards [driftCorrectedProcess_continuous B hB.continuous U, hLc] with w hb hc'
    exact ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp hb).mul
      (hc'.mul ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) k).comp (U w).continuous))
  have hm := (aestronglyMeasurable_finiteHorizon_extension Y hYa hYc).pow 2
  have he w : (c * Real.exp ((a + 1) * R w)) ^ 2 =
      c ^ 2 * Real.exp ((2 * (a + 1)) * R w) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hdom : Integrable (fun w => (c * Real.exp ((a + 1) * R w)) ^ 2) μ := by
    simp_rw [he]
    exact (FeynmanKacRegularityAux.exp_prefix_norm_integrable hB (2 * (a + 1)) (by positivity)).const_mul _
  have hi : Integrable (fun z : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) =>
      (c * Real.exp ((a + 1) * R z.2)) ^ 2) (timeProbabilityMeasure T μ) :=
    hdom.comp_snd (Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ))))
  apply hi.mono' (by
    convert hm using 1
    funext z
    change (if hz : z.1 ≤ T then (Y ⟨z.1, hz⟩ z.2) ^ 2 else 0) =
      (if hz : z.1 ≤ T then Y ⟨z.1, hz⟩ z.2 else 0) ^ 2
    split_ifs <;> norm_num)
  exact Eventually.of_forall fun z => by
    split
    · rename_i hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact by simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hc (Real.exp_nonneg _))).mpr (hb ⟨z.1, hz⟩ z.2)
    · simpa only [norm_zero] using sq_nonneg (c * Real.exp ((a + 1) * R z.2))

/-- Equivalent finite laws preserve convergence in measure of measurable
sequences. This transfers the reference quadratic sums in [BI-4.5]. -/
theorem tendstoInMeasure_of_absolutelyContinuous
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsFiniteMeasure Q]
    {F : ℕ → Ω → ℝ} {G : Ω → ℝ} (hQP : Q ≪ P)
    (hm : ∀ n, Measurable (F n)) (hlim : TendstoInMeasure P F atTop G) :
    TendstoInMeasure Q F atTop G := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨r, hr, h⟩ := (hlim.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨r, hr, hQP.ae_le h⟩

/-- Subtracting the continuous integrated drift leaves every coordinate
bracket equal to its Brownian bracket. The reference product sums and the
three finite-variation errors are checked before Brownian identification
under the equivalent law; [BI-4.5]. -/
theorem driftCorrectedProcess_coordinate_bracket
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P Q : Measure Ω}
    [IsFiniteMeasure Q] {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B P)
    (U : Ω → C(Iic T, EuclideanSpace ℝ ι))
    (hUa : ∀ u, Measurable[ℱ u.1] (fun w => U w u)) (hQP : Q ≪ P)
    (p : ℕ → TimePartition T) (hp : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
    (i j : ι) :
    TendstoInMeasure Q (fun n w => ∑ k : Fin (p n).count,
      (driftCorrectedProcess B U ((p n).point k.succ) w i -
        driftCorrectedProcess B U ((p n).point k.castSucc) w i) *
      (driftCorrectedProcess B U ((p n).point k.succ) w j -
        driftCorrectedProcess B U ((p n).point k.castSucc) w j)) atTop
      (fun _ => (if i = j then 1 else 0) * (T : ℝ)) := by
  let := hB.probability
  let A := fun u w => -(∫ v in Iic u, U w v ∂occupationTimeMeasure T)
  let X := driftCorrectedProcess B U
  have hA := integratedDrift_finiteVariation U hUa (P := P)
  have hstate u w k : X u w k = B u w k + A u w k := by
    change (B u w - ∫ v in Iic u, U w v ∂occupationTimeMeasure T) k = _
    simp only [sub_eq_add_neg]
    rfl
  let S := fun n w => ∑ k : Fin (p n).count,
    (B ((p n).point k.succ) w i - B ((p n).point k.castSucc) w i) *
    (B ((p n).point k.succ) w j - B ((p n).point k.castSucc) w j)
  let E := fun n w => (∑ k : Fin (p n).count,
    (X ((p n).point k.succ) w i - X ((p n).point k.castSucc) w i) *
    (X ((p n).point k.succ) w j - X ((p n).point k.castSucc) w j)) - S n w
  have hSm n : Measurable (S n) := by
    have hm u : Measurable (B u) := (hB.adapted u).mono (ℱ.le _) le_rfl
    dsimp only [S]
    fun_prop
  have hXm u : Measurable (X u) :=
    (driftCorrectedProcess_measurable B hB.adapted U hUa u).mono (ℱ.le _) le_rfl
  have hEm n : Measurable (E n) := by dsimp only [E]; fun_prop
  have hS : TendstoInMeasure P S atTop (fun _ => (if i = j then 1 else 0) * (T : ℝ)) := by
    have hh := (hB.tendsto_weighted_increment_product (fun _ _ => 1)
      (fun _ => measurable_const) (Eventually.of_forall fun _ => continuous_const)
      1 zero_le_one (Eventually.of_forall fun _ _ => by norm_num) p hp i j).2
    simpa only [one_mul, mul_one, Matrix.one_apply, integral_const,
      FeynmanKacRegularityAux.occupationTimeMeasure_real_univ, smul_eq_mul, mul_comm] using hh
  have hE : ∀ᵐ w ∂P, Tendsto (fun n => E n w) atTop (𝓝 0) := by
    filter_upwards [hB.continuous, hA.2.1, hA.2.2] with w hBc hAc hAv
    have hproj k := (EuclideanSpace.proj (𝕜 := ℝ) k).lipschitzWith.comp_boundedVariationOn hAv
    have hBA := TimePartition.tendsto_cross_finiteVariation p hp
      (fun u => B u w i) (fun u => A u w j)
      ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp hBc) (hproj j)
    have hAB := TimePartition.tendsto_cross_finiteVariation p hp
      (fun u => B u w j) (fun u => A u w i)
      ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) j).comp hBc) (hproj i)
    have hAA := TimePartition.tendsto_cross_finiteVariation p hp
      (fun u => A u w i) (fun u => A u w j)
      ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp hAc) (hproj j)
    have he n : E n w =
        (∑ k : Fin (p n).count,
          (B ((p n).point k.succ) w i - B ((p n).point k.castSucc) w i) *
          (A ((p n).point k.succ) w j - A ((p n).point k.castSucc) w j)) +
        (∑ k : Fin (p n).count,
          (B ((p n).point k.succ) w j - B ((p n).point k.castSucc) w j) *
          (A ((p n).point k.succ) w i - A ((p n).point k.castSucc) w i)) +
        (∑ k : Fin (p n).count,
          (A ((p n).point k.succ) w i - A ((p n).point k.castSucc) w i) *
          (A ((p n).point k.succ) w j - A ((p n).point k.castSucc) w j)) := by
      dsimp only [E, S]
      simp_rw [hstate]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    simpa only [he, zero_add] using (hBA.add hAB).add hAA
  have hEP := tendstoInMeasure_of_tendsto_ae (fun n => (hEm n).aestronglyMeasurable) hE
  have ht := tendstoInMeasure_real_binary S E
    (fun _ => (if i = j then 1 else 0) * (T : ℝ)) (fun _ => 0) hSm hEm hS hEP
    (fun z => z.1 + z.2) (by fun_prop)
  have hsum : TendstoInMeasure P (fun n w => ∑ k : Fin (p n).count,
      (X ((p n).point k.succ) w i - X ((p n).point k.castSucc) w i) *
      (X ((p n).point k.succ) w j - X ((p n).point k.castSucc) w j)) atTop
      (fun _ => (if i = j then 1 else 0) * (T : ℝ)) := by
    simpa only [E, add_sub_cancel, add_zero] using ht
  have hm n : Measurable (fun w => ∑ k : Fin (p n).count,
      (X ((p n).point k.succ) w i - X ((p n).point k.castSucc) w i) *
      (X ((p n).point k.succ) w j - X ((p n).point k.castSucc) w j)) := by fun_prop
  exact tendstoInMeasure_of_absolutelyContinuous hQP hm hsum

/-- Restricting the continuous drift to a prefix gives the same corrected
process at every time of that prefix. The two cumulative time integrals
agree on their literal carriers; [BI-4.5]. -/
theorem driftCorrectedProcess_restrictHorizon
    {Ω ι : Type*} [Fintype ι] {T : ℝ≥0}
    (B : Iic T → Ω → EuclideanSpace ℝ ι)
    (U : Ω → C(Iic T, EuclideanSpace ℝ ι)) (u : Iic T) (v : Iic u.1) (w : Ω) :
    driftCorrectedProcess (fun t w => B ⟨t.1, t.2.trans u.2⟩ w)
      (fun w => (U w).comp ⟨fun t : Iic u.1 => (⟨t.1, t.2.trans u.2⟩ : Iic T),
        continuous_subtype_val.subtype_mk _⟩) v w =
      driftCorrectedProcess B U ⟨v.1, v.2.trans u.2⟩ w := by
  let inc := fun t : Iic u.1 => (⟨t.1, t.2.trans u.2⟩ : Iic T)
  let Uu := fun w => (U w).comp
    (⟨inc, continuous_subtype_val.subtype_mk _⟩ : C(Iic u.1, Iic T))
  -- Both cumulative integrals are the integral on the same shorter horizon v.
  have hint : (∫ t in Iic v, Uu w t ∂occupationTimeMeasure u.1) =
      ∫ t in Iic (inc v), U w t ∂occupationTimeMeasure T := by
    rw [← (time_integral_restrictHorizon v (Uu w) (Uu w).continuous).2.2,
      ← (time_integral_restrictHorizon (inc v) (U w) (U w).continuous).2.2]
    rfl
  change B (inc v) w - (∫ t in Iic v, Uu w t ∂occupationTimeMeasure u.1) =
    B (inc v) w - (∫ t in Iic (inc v), U w t ∂occupationTimeMeasure T)
  rw [hint]

/-- Every prefix of the original corrected process has coordinate bracket
`δᵢⱼ u`. Restrict the reference Brownian motion and the same drift, identify
the corrected processes pointwise, and keep the same equivalent law Q;
this is the all-time bracket assertion preceding the exponential test in
[BI-4.5]. -/
theorem driftCorrectedProcess_coordinate_bracket_prefix
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P Q : Measure Ω}
    [IsFiniteMeasure Q] {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B P)
    (U : Ω → C(Iic T, EuclideanSpace ℝ ι))
    (hUa : ∀ t, Measurable[ℱ t.1] (fun w => U w t)) (hQP : Q ≪ P)
    (u : Iic T) (p : ℕ → TimePartition u.1)
    (hp : Tendsto (fun n => (p n).mesh) atTop (𝓝 0)) (i j : ι) :
    let inc := fun v : Iic u.1 => (⟨v.1, v.2.trans u.2⟩ : Iic T)
    TendstoInMeasure Q (fun n w => ∑ k : Fin (p n).count,
      (driftCorrectedProcess B U (inc ((p n).point k.succ)) w i -
        driftCorrectedProcess B U (inc ((p n).point k.castSucc)) w i) *
      (driftCorrectedProcess B U (inc ((p n).point k.succ)) w j -
        driftCorrectedProcess B U (inc ((p n).point k.castSucc)) w j)) atTop
      (fun _ => (if i = j then 1 else 0) * (u.1 : ℝ)) := by
  let inc := fun v : Iic u.1 => (⟨v.1, v.2.trans u.2⟩ : Iic T)
  let Uu := fun w => (U w).comp
    (⟨inc, continuous_subtype_val.subtype_mk _⟩ : C(Iic u.1, Iic T))
  have hUua v : Measurable[ℱ v.1] (fun w => Uu w v) := hUa (inc v)
  -- Apply the terminal calculation on this prefix, without changing either law.
  have hh := driftCorrectedProcess_coordinate_bracket (hB.restrict_provider u.2)
    Uu hUua hQP p hp i j
  simpa only [Uu, inc, driftCorrectedProcess_restrictHorizon] using hh

end PathLaws
end
