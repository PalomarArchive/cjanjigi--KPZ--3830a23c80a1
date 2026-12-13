module

public import KPZInvariance.Frozen.BI.K11ADriftHeat.FourPathFreeHeat
public import KPZInvariance.FourPath.DriftHeatAux
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace KPZInvariance
noncomputable local instance {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
/-- The uniform partition estimate from [BI-4.6], using the literal
coefficients and a constant chosen before scale and Brownian realization. -/
theorem fourPath_uniform_partition_bound_provider
    (T : ℝ≥0) (hT : 0 < T) (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∃ D : PathLaws.SmoothFeynmanKacData (Fin 4),
        (∀ y, D.potential y = fourPathPotential φ ε y) ∧
        (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) ∧
        D.growthIntercept = 0 ∧ D.growthRate = 2 ∧
        ∀ (μ : Measure (Fin 4 → C(ℝ≥0, ℝ)))
          (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 4 → C(ℝ≥0, ℝ)))),
          PathLaws.IsBrownianVectorOn ℱ 1 T (fun u w => PathLaws.brownianVectorEval u.1 w) μ →
          ∀ q : ℝ≥0, q ≤ T → ∀ x : EuclideanSpace ℝ (Fin 4),
            (∀ w, Integrable
              (fun u : Iic q => D.potential (x + PathLaws.brownianVectorEval u.1 w))
              (PathLaws.occupationTimeMeasure q)) ∧
            Integrable (PathLaws.feynmanKacWeight D q x) μ ∧
            PathLaws.feynmanKac μ D q x ≠ ∞ ∧
            (PathLaws.feynmanKac μ D q x).toReal = ∫ w, PathLaws.feynmanKacWeight D q x w ∂μ ∧
            1 ≤ (PathLaws.feynmanKac μ D q x).toReal ∧
            (PathLaws.feynmanKac μ D q x).toReal ≤ C * Real.exp (2 * ∑ i : Fin 4, |x i|) := by
  have _hT := hT
  obtain ⟨C, hC, hmoment⟩ := DriftHeatAux.weight_moment_bound T φ 1 zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro ε hε
  obtain ⟨data, hV, hG, hI, hR⟩ := exists_fourPath_smooth_data φ ε hε
  refine ⟨data, hV, hG, hI, hR, ?_⟩
  intro μ ℱ hBrown q hq x
  have htime := PathLaws.feynmanKac_time_integrable_provider data q x
  obtain ⟨hi, _, _, hfin, heq⟩ :=
    PathLaws.feynmanKac_integrable_pos_provider μ ℱ T data hBrown q hq x
  -- Nonnegative potential and terminal reward give the lower bound.
  have hlower := (PathLaws.one_le_feynmanKac_provider μ ℱ T data hBrown
    (fun y => by rw [hV]; exact fourPathPotential_nonneg_provider φ ε hε y)
    (fun y => by rw [hG]; exact (fourPathTerminalLog_growth_provider φ ε hε y).1)
    q hq x).2
  refine ⟨htime, hi, hfin, heq, hlower, ?_⟩
  -- The shared potential/terminal Cauchy–Schwarz bound at moment order one.
  rw [heq]
  simpa only [Real.rpow_one, mul_one] using
    (hmoment ε hε data hV hG μ ℱ hBrown q hq x).2
/-- Move the free heat derivative onto the terminal reward, including at
zero time, using its partial derivative bound from [BI-4.6]. -/
theorem fourPath_free_heat_gradient_bound_provider
    (T : ℝ≥0) (hT : 0 < T) (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∀ q : ℝ≥0, q ≤ T →
        (∀ y : EuclideanSpace ℝ (Fin 4),
          Integrable (fun z => Real.exp (fourPathTerminalLog φ ε (y + z)))
            (multivariateGaussian 0 ((q : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)))) ∧
        (∀ y : EuclideanSpace ℝ (Fin 4),
          0 < fourPathFreeHeat φ ε q y ∧ fourPathFreeHeat φ ε q y ≠ ∞ ∧
          (fourPathFreeHeat φ ε q y).toReal =
            ∫ z, Real.exp (fourPathTerminalLog φ ε (y + z))
              ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) ∧
        Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin 4) =>
          (fourPathFreeHeat φ ε q y).toReal) ∧
        ∀ (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
          Integrable (fun z => Real.exp (fourPathTerminalLog φ ε (x + z)) *
            fderiv ℝ (fourPathTerminalLog φ ε) (x + z)
              (EuclideanSpace.basisFun (Fin 4) ℝ i))
            (multivariateGaussian 0 ((q : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) ∧
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) =>
            (fourPathFreeHeat φ ε q y).toReal) x
                (EuclideanSpace.basisFun (Fin 4) ℝ i) =
            ∫ z, Real.exp (fourPathTerminalLog φ ε (x + z)) *
              fderiv ℝ (fourPathTerminalLog φ ε) (x + z)
                (EuclideanSpace.basisFun (Fin 4) ℝ i)
              ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
          |fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) =>
            (fourPathFreeHeat φ ε q y).toReal) x
                (EuclideanSpace.basisFun (Fin 4) ℝ i)| ≤
            C * Real.exp (2 * ∑ j : Fin 4, |x j|) := by
  have _hT := hT
  let B := 2 * Real.exp ((T : ℝ) * (4 * 2) ^ 2 / 2)
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨4 * B, by positivity, ?_⟩
  intro ε hε q hq
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4))
    ((q : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
  let G := fourPathTerminalLog φ ε
  let F := fun y : EuclideanSpace ℝ (Fin 4) => Real.exp (G y)
  have hG : ContDiff ℝ 1 G := (fourPathTerminalLog_smooth_provider φ ε hε).of_le (by norm_num)
  have hF : ContDiff ℝ 1 F := hG.exp
  have hDF (y) : fderiv ℝ F y = F y • fderiv ℝ G y :=
    ((hG.differentiable one_ne_zero y).hasFDerivAt.exp).fderiv
  have hGnorm (y) : ‖fderiv ℝ G y‖ ≤ 16 := by
    simpa only [show (4 : ℝ) * 4 = 16 by norm_num] using
      norm_le_four_partials (fderiv ℝ G y) 4 (by norm_num)
        (fourPathTerminalLog_partial_bound_provider φ ε hε y)
  -- Gaussian coordinate laws include the Dirac law at q = 0.
  have hl (i : Fin 4) : HasLaw (fun z : EuclideanSpace ℝ (Fin 4) => z i)
      (gaussianReal 0 q) ν := by
    have h := (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 4)))
      (Matrix.PosSemidef.one.smul q.2) (i := i)).hasLaw
    simp only [PiLp.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    convert! h using 1
    exact congrArg (gaussianReal 0) Real.toNNReal_coe.symm
  have hE := PathLaws.FeynmanKacRegularityAux.integrable_exp_sum_abs ν
    (fun i z => z i) (fun _ => q) hl 2
  have hscalar (i : Fin 4) : Integrable (fun z : EuclideanSpace ℝ (Fin 4) =>
      Real.exp ((4 * 2) * |z i|)) ν := by
    simpa only [Function.comp_def] using (hl i).integrable_comp
      (GaussianAnalysis.integral_exp_mul_abs_gaussianReal_le q (4 * 2)).1
  have hscalarBound (i : Fin 4) : (∫ z, Real.exp ((4 * 2) * |z i|) ∂ν) ≤ B := by
    have he := (hl i).integral_comp (f := fun z : ℝ => Real.exp ((4 * 2) * |z|)) (by fun_prop)
    simp only [Function.comp_def] at he
    rw [he]
    exact (GaussianAnalysis.integral_exp_mul_abs_gaussianReal_le q _).2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show (q : ℝ) ≤ T from hq) (sq_nonneg _)) (by norm_num))) (by norm_num))
  have hEBound : (∫ z, Real.exp (2 * ∑ i : Fin 4, |z i|) ∂ν) ≤ B := by
    calc
      _ ≤ ∫ z, (4 : ℝ)⁻¹ * ∑ i : Fin 4, Real.exp ((4 * 2) * |z i|) ∂ν :=
        integral_mono hE ((integrable_finsetSum Finset.univ fun i _ => hscalar i).const_mul _)
          (fun z => by simpa only [Fintype.card_fin, Nat.cast_ofNat, mul_assoc, Finset.mul_sum]
            using PathLaws.exp_sum_le_average (fun i : Fin 4 => 2 * |z i|))
      _ = (4 : ℝ)⁻¹ * ∑ i : Fin 4, ∫ z, Real.exp ((4 * 2) * |z i|) ∂ν := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hscalar i]
      _ ≤ (4 : ℝ)⁻¹ * ∑ _i : Fin 4, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hscalarBound i) (by norm_num)
      _ = B := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hweight (y z : EuclideanSpace ℝ (Fin 4)) : F (y + z) ≤
      Real.exp (2 * ∑ i : Fin 4, |y i|) * Real.exp (2 * ∑ i : Fin 4, |z i|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact (fourPathTerminalLog_growth_provider φ ε hε (y + z)).2.trans (by
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => abs_add_le _ _) (by norm_num))
  have hint (y) : Integrable (fun z => F (y + z)) ν :=
    (hE.const_mul _).mono' (by fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hweight y z)
  have hreal (y) : (fourPathFreeHeat φ ε q y).toReal = ∫ z, F (y + z) ∂ν := by
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => Real.exp_nonneg _)
      (hint y).aestronglyMeasurable).symm
  -- Differentiate exp(Gε) directly, with a Gaussian envelope on a ball of starts.
  have hderiv (x) : Integrable (fun z => fderiv ℝ F (x + z)) ν ∧
      HasFDerivAt (fun y => ∫ z, F (y + z) ∂ν) (∫ z, fderiv ℝ F (x + z) ∂ν) x := by
    let M := 16 * Real.exp (2 * ((∑ i : Fin 4, |x i|) + 4))
    have hb (z y : EuclideanSpace ℝ (Fin 4)) (hy : y ∈ Metric.ball x 1) :
        ‖fderiv ℝ F (y + z)‖ ≤ M * Real.exp (2 * ∑ i : Fin 4, |z i|) := by
      have hyx : ‖y - x‖ ≤ 1 := (by simpa only [Metric.mem_ball, dist_eq_norm] using hy : ‖y - x‖ < 1).le
      have hsum : (∑ i : Fin 4, |y i|) ≤ (∑ i : Fin 4, |x i|) + 4 := by
        calc
          _ ≤ ∑ i : Fin 4, (|x i| + 1) := Finset.sum_le_sum fun i _ => by
            have hc : |y i - x i| ≤ ‖y - x‖ := by
              simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
            have ha : |y i| ≤ |y i - x i| + |x i| := by
              simpa only [sub_add_cancel] using abs_add_le (y i - x i) (x i)
            linarith only [ha, hc.trans hyx]
          _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hDF, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ (Real.exp (2 * ∑ i : Fin 4, |y i|) * Real.exp (2 * ∑ i : Fin 4, |z i|)) * 16 :=
          mul_le_mul (hweight y z) (hGnorm _) (norm_nonneg _) (by positivity)
        _ ≤ (Real.exp (2 * ((∑ i : Fin 4, |x i|) + 4)) * Real.exp (2 * ∑ i : Fin 4, |z i|)) * 16 := by
          gcongr
        _ = _ := by ring
    have hdi : Integrable (fun z => fderiv ℝ F (x + z)) ν :=
      (hE.const_mul M).mono' (by fun_prop) (ae_of_all _ fun z => hb z x (Metric.mem_ball_self zero_lt_one))
    refine ⟨hdi, ?_⟩
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y z => F (y + z)) (F' := fun y z => fderiv ℝ F (y + z))
      (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
      (Filter.Eventually.of_forall fun _ => by fun_prop) (hint x)
      (by fun_prop) (ae_of_all _ hb) (hE.const_mul M)
    exact ae_of_all _ fun z y _ => by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
        (hF.differentiable one_ne_zero (y + z)).hasFDerivAt.comp y ((hasFDerivAt_id y).add_const z)
  refine ⟨hint, fun y => ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, hreal y⟩
    · change 0 < ∫⁻ z, ENNReal.ofReal (F (y + z)) ∂ν
      have hm : Measurable (fun z : EuclideanSpace ℝ (Fin 4) => ENNReal.ofReal (F (y + z))) :=
        ((hF.continuous.comp (continuous_const.add continuous_id)).measurable).ennreal_ofReal
      rw [lintegral_pos_iff_support hm]
      have hs : Function.support (fun z => ENNReal.ofReal (F (y + z))) = univ := by
        ext z
        simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le,
          F, Real.exp_pos, mem_univ]
      rw [hs, measure_univ]
      exact zero_lt_one
    · exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => Real.exp_nonneg _)).mp (hint y).2).ne
  · intro x
    simp_rw [hreal]
    exact (hderiv x).2.differentiableAt
  · intro x i
    let e := EuclideanSpace.basisFun (Fin 4) ℝ i
    have hpartial (z) : fderiv ℝ F (x + z) e = F (x + z) * fderiv ℝ G (x + z) e := by
      rw [hDF, smul_apply, smul_eq_mul]
    have hdi := (ContinuousLinearMap.apply ℝ ℝ e).integrable_comp (hderiv x).1
    have heq : fderiv ℝ (fun y => (fourPathFreeHeat φ ε q y).toReal) x e =
        ∫ z, F (x + z) * fderiv ℝ G (x + z) e ∂ν := by
      simp_rw [hreal]
      rw [(hderiv x).2.fderiv, ContinuousLinearMap.integral_apply (hderiv x).1]
      exact integral_congr_ae (ae_of_all _ hpartial)
    refine ⟨hdi.congr (ae_of_all _ hpartial), heq, ?_⟩
    -- The terminal partial is at most four, followed by the Gaussian moment bound.
    rw [heq]
    calc
      _ ≤ ∫ z, |F (x + z) * fderiv ℝ G (x + z) e| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ z, 4 * (Real.exp (2 * ∑ j : Fin 4, |x j|) * Real.exp (2 * ∑ j : Fin 4, |z j|)) ∂ν := by
        apply integral_mono (hdi.congr (ae_of_all _ hpartial)).abs ((hE.const_mul _).const_mul 4)
        intro z
        change |F (x + z) * fderiv ℝ G (x + z) e| ≤ _
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_left (fourPathTerminalLog_partial_bound_provider φ ε hε _ i) (Real.exp_nonneg _)).trans
          (by
            change F (x + z) * 4 ≤ _
            rw [mul_comm (F (x + z)) 4]
            exact mul_le_mul_of_nonneg_left (hweight x z) (by norm_num : (0 : ℝ) ≤ 4))
      _ = 4 * Real.exp (2 * ∑ j : Fin 4, |x j|) * ∫ z, Real.exp (2 * ∑ j : Fin 4, |z j|) ∂ν := by
        rw [integral_const_mul, integral_const_mul]; ring
      _ ≤ 4 * Real.exp (2 * ∑ j : Fin 4, |x j|) * B :=
        mul_le_mul_of_nonneg_left hEBound (by positivity)
      _ = _ := by ring
/-- Sum the six difference-direction convolutions and apply the weighted
product Gaussian estimates of [BI-4.6]. -/
theorem fourPath_potential_heat_bounds_provider
    (T : ℝ≥0) (hT : 0 < T) (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∀ (v : ℝ) (hv : 0 < v), v ≤ T → ∀ x : EuclideanSpace ℝ (Fin 4),
        Integrable (fun z : Fin 4 → ℝ =>
          GaussianAnalysis.productGaussianDensity (4 * v) (by positivity) z *
            fourPathPotential φ ε (x + WithLp.toLp 2 z)) ∧
        (∫ z : Fin 4 → ℝ,
          GaussianAnalysis.productGaussianDensity (4 * v) (by positivity) z *
            fourPathPotential φ ε (x + WithLp.toLp 2 z)) ≤
          C * min (1 / Real.sqrt v) (ε : ℝ)⁻¹ ∧
        ∀ i : Fin 4,
          Integrable (fun z : Fin 4 → ℝ =>
            |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
              Real.exp (2 * ∑ j : Fin 4, |z j|) *
              fourPathPotential φ ε (x + WithLp.toLp 2 z)) ∧
          (∫ z : Fin 4 → ℝ,
            |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
              Real.exp (2 * ∑ j : Fin 4, |z j|) *
              fourPathPotential φ ε (x + WithLp.toLp 2 z)) ≤
            (C / Real.sqrt v) * min (1 / Real.sqrt v) (ε : ℝ)⁻¹ ∧
          Integrable (fun z : Fin 4 → ℝ =>
            |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
              (∑ j : Fin 4, |z j|) * Real.exp (2 * ∑ j : Fin 4, |z j|) *
              fourPathPotential φ ε (x + WithLp.toLp 2 z)) ∧
          (∫ z : Fin 4 → ℝ,
            |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
              (∑ j : Fin 4, |z j|) * Real.exp (2 * ∑ j : Fin 4, |z j|) *
              fourPathPotential φ ε (x + WithLp.toLp 2 z)) ≤
            C * min (1 / Real.sqrt v) (ε : ℝ)⁻¹ := by
  obtain ⟨P, hP, hp⟩ := DriftHeatAux.potential_density_bound φ
  obtain ⟨K, hK, hk⟩ := GaussianAnalysis.productGaussianDensity_weighted_bounds_provider
    4 2 T (by norm_num) (show (0 : ℝ) < T from hT)
  let C := P * (1 + K)
  have hPC : P ≤ C := by dsimp only [C]; nlinarith only [hP, hK]
  have hPKC : K * P ≤ C := by dsimp only [C]; nlinarith only [hP]
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro ε hε v hv hvT x
  have he : 0 < (ε : ℝ) := ε.property
  let m := min (1 / Real.sqrt v) (ε : ℝ)⁻¹
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hd := hp ε hε (4 * v) (by positivity) x
  have hinv : 1 / Real.sqrt (4 * v) ≤ 1 / Real.sqrt v := by
    apply one_div_le_one_div_of_le hs
    exact Real.sqrt_le_sqrt (by linarith only [hv])
  have hbase : (∫ z : Fin 4 → ℝ,
      GaussianAnalysis.productGaussianDensity (4 * v) (by positivity) z *
        fourPathPotential φ ε (x + WithLp.toLp 2 z)) ≤ P * m :=
    hd.2.trans (mul_le_mul_of_nonneg_left (min_le_min hinv le_rfl) hP.le)
  refine ⟨hd.1, hbase.trans (mul_le_mul_of_nonneg_right hPC hm), ?_⟩
  intro i
  have hn (z : Fin 4 → ℝ) : 0 ≤ fourPathPotential φ ε (x + WithLp.toLp 2 z) :=
    fourPathPotential_nonneg_provider φ ε hε _
  have hvc := (fourPathPotential_smooth_provider φ ε hε).continuous
  have hdc : Continuous (GaussianAnalysis.productGaussianDensity (n := 4) v hv) := by
    unfold GaussianAnalysis.productGaussianDensity gaussianPDFReal
    fun_prop
  have hderc : Continuous (GaussianAnalysis.productGaussianDensityDeriv v hv i) := by
    unfold GaussianAnalysis.productGaussianDensityDeriv
    exact ((continuous_apply i).neg.div_const v).mul hdc
  have hkb := (hk v hv hvT).2 i
  simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs] at hkb
  -- Multiply the weighted kernel majorants by the nonnegative potential.
  have hb1 (z : Fin 4 → ℝ) :
      |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
        Real.exp (2 * ∑ j : Fin 4, |z j|) * fourPathPotential φ ε (x + WithLp.toLp 2 z) ≤
      (K / Real.sqrt v) * (GaussianAnalysis.productGaussianDensity (4 * v) (by positivity) z *
        fourPathPotential φ ε (x + WithLp.toLp 2 z)) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hkb z).1 (hn z)
  have hb2 (z : Fin 4 → ℝ) :
      |GaussianAnalysis.productGaussianDensityDeriv v hv i z| * (∑ j : Fin 4, |z j|) *
        Real.exp (2 * ∑ j : Fin 4, |z j|) * fourPathPotential φ ε (x + WithLp.toLp 2 z) ≤
      K * (GaussianAnalysis.productGaussianDensity (4 * v) (by positivity) z *
        fourPathPotential φ ε (x + WithLp.toLp 2 z)) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hkb z).2 (hn z)
  have hi1 : Integrable (fun z : Fin 4 → ℝ =>
      |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
        Real.exp (2 * ∑ j : Fin 4, |z j|) * fourPathPotential φ ε (x + WithLp.toLp 2 z)) := by
    apply (hd.1.const_mul (K / Real.sqrt v)).mono' (by fun_prop (disch := assumption))
    exact Filter.Eventually.of_forall fun z => by
      have hnonneg : 0 ≤ |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
          Real.exp (2 * ∑ j : Fin 4, |z j|) * fourPathPotential φ ε (x + WithLp.toLp 2 z) :=
        mul_nonneg (by positivity) (hn z)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hb1 z
  have hi2 : Integrable (fun z : Fin 4 → ℝ =>
      |GaussianAnalysis.productGaussianDensityDeriv v hv i z| * (∑ j : Fin 4, |z j|) *
        Real.exp (2 * ∑ j : Fin 4, |z j|) * fourPathPotential φ ε (x + WithLp.toLp 2 z)) := by
    apply (hd.1.const_mul K).mono' (by fun_prop (disch := assumption))
    exact Filter.Eventually.of_forall fun z => by
      have hnonneg : 0 ≤ |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
          (∑ j : Fin 4, |z j|) * Real.exp (2 * ∑ j : Fin 4, |z j|) *
            fourPathPotential φ ε (x + WithLp.toLp 2 z) :=
        mul_nonneg (by positivity) (hn z)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hb2 z
  refine ⟨hi1, ?_, hi2, ?_⟩
  · calc
      _ ≤ ∫ z : Fin 4 → ℝ, (K / Real.sqrt v) *
          (GaussianAnalysis.productGaussianDensity (4 * v) (by positivity) z *
            fourPathPotential φ ε (x + WithLp.toLp 2 z)) :=
        integral_mono hi1 (hd.1.const_mul _) hb1
      _ ≤ (K / Real.sqrt v) * (P * m) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hbase (by positivity)
      _ ≤ (C / Real.sqrt v) * m := by
        have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hPKC hs.le) hm
        convert hh using 1; ring
  · calc
      _ ≤ ∫ z : Fin 4 → ℝ, K *
          (GaussianAnalysis.productGaussianDensity (4 * v) (by positivity) z *
            fourPathPotential φ ε (x + WithLp.toLp 2 z)) :=
        integral_mono hi2 (hd.1.const_mul _) hb2
      _ ≤ K * (P * m) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hbase hK.le
      _ ≤ C * m := by simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right hPKC hm

/-- The differentiated heat convolution is bounded by the weighted kernel
majorant in [BI-4.6], after factoring out the start envelope. -/
theorem duhamel_coordinate_majorant
    (T : ℝ≥0) (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1)
    (D : PathLaws.SmoothFeynmanKacData (Fin 4))
    (hV : ∀ y, D.potential y = fourPathPotential φ ε y)
    (μ : Measure (Fin 4 → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 4 → C(ℝ≥0, ℝ))))
    (hBrown : PathLaws.IsBrownianVectorOn ℱ 1 T
      (fun u w => PathLaws.brownianVectorEval u.1 w) μ)
    (P K : ℝ) (hP : 0 ≤ P)
    (hpartition : ∀ r : ℝ≥0, r ≤ T → ∀ y : EuclideanSpace ℝ (Fin 4),
      (PathLaws.feynmanKac μ D r y).toReal ≤ P * Real.exp (2 * ∑ j : Fin 4, |y j|))
    (r : ℝ≥0) (hr : r ≤ T) (v : ℝ) (hv : 0 < v)
    (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4)
    (hi : Integrable (fun z : Fin 4 → ℝ =>
      |GaussianAnalysis.productGaussianDensityDeriv v hv i z| * Real.exp (2 * ∑ j : Fin 4, |z j|) *
        fourPathPotential φ ε (x + WithLp.toLp 2 z)))
    (hb : (∫ z : Fin 4 → ℝ,
      |GaussianAnalysis.productGaussianDensityDeriv v hv i z| * Real.exp (2 * ∑ j : Fin 4, |z j|) *
        fourPathPotential φ ε (x + WithLp.toLp 2 z)) ≤ K) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 4) => (z i / v) * D.potential (x + z) *
      (PathLaws.feynmanKac μ D r (x + z)).toReal)
      (multivariateGaussian 0 (v • (1 : Matrix (Fin 4) (Fin 4) ℝ))) ∧
    |∫ z : EuclideanSpace ℝ (Fin 4), (z i / v) * D.potential (x + z) *
      (PathLaws.feynmanKac μ D r (x + z)).toReal
      ∂multivariateGaussian 0 (v • (1 : Matrix (Fin 4) (Fin 4) ℝ))| ≤
        (P * Real.exp (2 * ∑ j : Fin 4, |x j|)) * K := by
  let H := fun y : EuclideanSpace ℝ (Fin 4) => (PathLaws.feynmanKac μ D r y).toReal
  have hHcont : Continuous H :=
    (PathLaws.feynmanKac_spatial_derivatives_provider μ ℱ T D hBrown r hr 0 0 0).2.1.continuous
  have hVcont := D.potential.continuous
  let c := P * Real.exp (2 * ∑ j : Fin 4, |x j|)
  have hc : 0 ≤ c := mul_nonneg hP (Real.exp_pos _).le
  have hbound (z : Fin 4 → ℝ) :
      |GaussianAnalysis.productGaussianDensity v hv z *
        ((WithLp.toLp 2 z i / v) * D.potential (x + WithLp.toLp 2 z) * H (x + WithLp.toLp 2 z))| ≤
      c * (|GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
        Real.exp (2 * ∑ j : Fin 4, |z j|) * fourPathPotential φ ε (x + WithLp.toLp 2 z)) := by
    have htri : (∑ j : Fin 4, |(x + WithLp.toLp 2 z) j|) ≤
        (∑ j : Fin 4, |x j|) + ∑ j : Fin 4, |z j| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => abs_add_le _ _
    have hh : H (x + WithLp.toLp 2 z) ≤ c * Real.exp (2 * ∑ j : Fin 4, |z j|) := by
      apply (hpartition r hr _).trans
      dsimp only [c]
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [htri])) hP
    have hdn : 0 ≤ GaussianAnalysis.productGaussianDensity v hv z :=
      Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
    have hvn := fourPathPotential_nonneg_provider φ ε hε (x + WithLp.toLp 2 z)
    have hhn : 0 ≤ H (x + WithLp.toLp 2 z) := ENNReal.toReal_nonneg
    rw [hV, abs_mul, abs_mul, abs_mul, abs_of_nonneg hdn, abs_of_nonneg hvn,
      abs_of_nonneg hhn, abs_div, abs_of_pos hv]
    have hd : |GaussianAnalysis.productGaussianDensityDeriv v hv i z| =
        (|z i| / v) * GaussianAnalysis.productGaussianDensity v hv z := by
      rw [GaussianAnalysis.productGaussianDensityDeriv, abs_mul, abs_div, abs_neg,
        abs_of_pos hv, abs_of_nonneg hdn]
    rw [hd]
    have hm := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ GaussianAnalysis.productGaussianDensity v hv z * (|z i| / v) *
        fourPathPotential φ ε (x + WithLp.toLp 2 z) from by positivity)
    convert hm using 1 <;> ring
  have hdi : Integrable (fun z : Fin 4 → ℝ => GaussianAnalysis.productGaussianDensity v hv z *
      ((WithLp.toLp 2 z i / v) * D.potential (x + WithLp.toLp 2 z) * H (x + WithLp.toLp 2 z))) := by
    apply (hi.const_mul c).mono' (by
      have hd : Continuous (GaussianAnalysis.productGaussianDensity (n := 4) v hv) := by
        unfold GaussianAnalysis.productGaussianDensity gaussianPDFReal
        fun_prop
      fun_prop) (Filter.Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using hbound z)
  have hkernel := DriftHeatAux.gaussian_integral_density v hv
    (fun z => (z i / v) * D.potential (x + z) * H (x + z)) (by fun_prop) hdi
  refine ⟨hkernel.1, ?_⟩
  rw [hkernel.2]
  calc
    _ ≤ ∫ z : Fin 4 → ℝ, |GaussianAnalysis.productGaussianDensity v hv z *
        ((WithLp.toLp 2 z i / v) * D.potential (x + WithLp.toLp 2 z) * H (x + WithLp.toLp 2 z))| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z : Fin 4 → ℝ, c *
        (|GaussianAnalysis.productGaussianDensityDeriv v hv i z| * Real.exp (2 * ∑ j : Fin 4, |z j|) *
          fourPathPotential φ ε (x + WithLp.toLp 2 z)) := integral_mono hdi.abs (hi.const_mul c) hbound
    _ ≤ c * K := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb hc

/-- Differentiated Duhamel and the heat-time estimate give the uniform
logarithmic gradient bound, with the same data witness; [BI-4.6]. -/
theorem fourPath_logarithmic_gradient_bound_provider
    (T : ℝ≥0) (hT : 0 < T) (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∃ D : PathLaws.SmoothFeynmanKacData (Fin 4),
        (∀ y, D.potential y = fourPathPotential φ ε y) ∧
        (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) ∧
        D.growthIntercept = 0 ∧ D.growthRate = 2 ∧
        ∀ (μ : Measure (Fin 4 → C(ℝ≥0, ℝ)))
          (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 4 → C(ℝ≥0, ℝ)))),
          PathLaws.IsBrownianVectorOn ℱ 1 T (fun u w => PathLaws.brownianVectorEval u.1 w) μ →
          ∀ q : ℝ≥0, q ≤ T →
            ContDiff ℝ 2 (fun y => (PathLaws.feynmanKac μ D q y).toReal) ∧
            ∀ x : EuclideanSpace ℝ (Fin 4),
              (∀ w, Integrable
                (fun u : Iic q => D.potential (x + PathLaws.brownianVectorEval u.1 w))
                (PathLaws.occupationTimeMeasure q)) ∧
              Integrable (PathLaws.feynmanKacWeight D q x) μ ∧
              PathLaws.feynmanKac μ D q x ≠ ∞ ∧
              (PathLaws.feynmanKac μ D q x).toReal = ∫ w, PathLaws.feynmanKacWeight D q x w ∂μ ∧
              1 ≤ (PathLaws.feynmanKac μ D q x).toReal ∧
              (PathLaws.feynmanKac μ D q x).toReal ≤
                C * Real.exp (2 * ∑ i : Fin 4, |x i|) ∧
              ‖fderiv ℝ (fun y => (PathLaws.feynmanKac μ D q y).toReal) x‖ ≤
                C * Real.exp (2 * ∑ i : Fin 4, |x i|) *
                  (1 + |Real.log (ε : ℝ)|) ∧
              ‖gradient (fun y => Real.log (PathLaws.feynmanKac μ D q y).toReal) x‖ ≤
                C * Real.exp (2 * ∑ i : Fin 4, |x i|) *
                  (1 + |Real.log (ε : ℝ)|) := by
  obtain ⟨P, hP, hp⟩ := fourPath_uniform_partition_bound_provider T hT φ
  obtain ⟨F, hF, hf⟩ := fourPath_free_heat_gradient_bound_provider T hT φ
  obtain ⟨K, hK, hk⟩ := fourPath_potential_heat_bounds_provider T hT φ
  obtain ⟨L, hL, hl⟩ := fourPath_heat_time_log_bound_provider T hT
  let M := F + P * K * L
  let C := P + 4 * M
  have hM : 0 < M := by dsimp only [M]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hPC : P ≤ C := by dsimp only [C]; linarith only [hM]
  have hMC : 4 * M ≤ C := by dsimp only [C]; linarith only [hP]
  refine ⟨C, hC, ?_⟩
  intro ε hε
  obtain ⟨data, hV, hG, hI, hR, hd⟩ := hp ε hε
  refine ⟨data, hV, hG, hI, hR, ?_⟩
  intro μ ℱ hBrown q hq
  have hreg := (PathLaws.feynmanKac_spatial_derivatives_provider μ ℱ T data hBrown q hq 0 0 0).2.1
  refine ⟨hreg, ?_⟩
  intro x
  have hdx := hd μ ℱ hBrown q hq x
  let E := Real.exp (2 * ∑ j : Fin 4, |x j|)
  let A := 1 + |Real.log (ε : ℝ)|
  have hE : 0 < E := Real.exp_pos _
  have hA : 1 ≤ A := le_add_of_nonneg_right (abs_nonneg _)
  have hGfun : (data.terminalLog : EuclideanSpace ℝ (Fin 4) → ℝ) = fourPathTerminalLog φ ε := funext hG
  -- Integrate the positive-time majorant through the literal occupation measure.
  let f := fun v : ℝ => (1 / Real.sqrt v) * min (1 / Real.sqrt v) (ε : ℝ)⁻¹
  let ν := (PathLaws.occupationTimeMeasure q).restrict {v : Iic q | 0 < v.1}
  have ht := hl ε hε q hq
  have htmap := DriftHeatAux.positive_time_map q
  have hti : Integrable (fun v : Iic q => f (v.1 : ℝ)) ν :=
    (htmap.integrable_comp ht.1.aestronglyMeasurable).mpr ht.1
  have htb : (∫ v : Iic q, f (v.1 : ℝ) ∂ν) ≤ L * A := by
    have he := htmap.hasLaw.integral_comp ht.1.aestronglyMeasurable
    have heq : (∫ v : Iic q, f (v.1 : ℝ) ∂ν) = ∫ v : ℝ in Ioc 0 (q : ℝ), f v := by
      simpa only [Function.comp_def] using he
    exact heq.trans_le ht.2
  have hcoord (i : Fin 4) :
      |fderiv ℝ (fun y => (PathLaws.feynmanKac μ data q y).toReal) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i)| ≤ M * E * A := by
    have hduh := PathLaws.feynmanKac_duhamel_fderiv_provider μ ℱ T data hBrown q hq x i
    let J := fun v : Iic q => ∫ z : EuclideanSpace ℝ (Fin 4),
      (z i / (v.1 : ℝ)) * data.potential (x + z) *
        (PathLaws.feynmanKac μ data (q - v.1) (x + z)).toReal
        ∂multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    have hJi : Integrable J ν := hduh.2.2.2.1
    have hJb : ∀ v : Iic q, 0 < v.1 → |J v| ≤ (P * E * K) * f (v.1 : ℝ) := by
      intro v hv
      have hvT : (v.1 : ℝ) ≤ T := show (v.1 : ℝ≥0) ≤ T from v.2.trans hq
      have hh := ((hk ε hε (v.1 : ℝ) (show (0 : ℝ) < v.1 from hv) hvT x).2.2 i)
      have hb := duhamel_coordinate_majorant T φ ε hε data hV μ ℱ hBrown P
        ((K / Real.sqrt (v.1 : ℝ)) * min (1 / Real.sqrt (v.1 : ℝ)) (ε : ℝ)⁻¹) hP.le
        (fun r hr y => (hd μ ℱ hBrown r hr y).2.2.2.2.2)
        (q - v.1) ((tsub_le_self : q - v.1 ≤ q).trans hq) (v.1 : ℝ)
        (show (0 : ℝ) < v.1 from hv) x i hh.1 hh.2.1
      convert hb.2 using 1 ; dsimp only [J, E, f] ; ring
    have hJ : |∫ v : Iic q, J v ∂ν| ≤ (P * E * K) * (L * A) := by
      calc
        _ ≤ ∫ v : Iic q, |J v| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ v : Iic q, (P * E * K) * f (v.1 : ℝ) ∂ν := by
          apply integral_mono_ae hJi.abs (hti.const_mul _)
          filter_upwards [ae_restrict_mem ((isOpen_lt continuous_const continuous_subtype_val).measurableSet : MeasurableSet {v : Iic q | 0 < v.1})] with v hv
          exact hJb v hv
        _ ≤ (P * E * K) * (L * A) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left htb (by positivity)
    have hfree := (hf ε hε q hq).2.2.2 x i
    have hfreebound : |∫ z : EuclideanSpace ℝ (Fin 4), Real.exp (data.terminalLog (x + z)) *
        fderiv ℝ data.terminalLog (x + z) (EuclideanSpace.basisFun (Fin 4) ℝ i)
        ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))| ≤ F * E := by
      rw [hGfun, ← hfree.2.1]
      exact hfree.2.2
    rw [hduh.2.2.2.2]
    calc
      _ ≤ |∫ z : EuclideanSpace ℝ (Fin 4), Real.exp (data.terminalLog (x + z)) *
          fderiv ℝ data.terminalLog (x + z) (EuclideanSpace.basisFun (Fin 4) ℝ i)
          ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))| +
          |∫ v : Iic q, J v ∂ν| := abs_add_le _ _
      _ ≤ F * E + (P * E * K) * (L * A) := add_le_add hfreebound hJ
      _ ≤ (F * E) * A + (P * E * K) * (L * A) :=
        add_le_add (le_mul_of_one_le_right (mul_nonneg hF.le hE.le) hA) le_rfl
      _ = M * E * A := by dsimp only [M]; ring
  -- Four coordinate bounds control the differential; H ≥ 1 controls its logarithm.
  have hnorm : ‖fderiv ℝ (fun y => (PathLaws.feynmanKac μ data q y).toReal) x‖ ≤ C * E * A := by
    have hh := norm_le_four_partials _ (M * E * A) (by positivity) hcoord
    apply hh.trans
    have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC hE.le)
      (le_trans zero_le_one hA)
    convert hb using 1 ; ring
  refine ⟨hdx.1, hdx.2.1, hdx.2.2.1, hdx.2.2.2.1, hdx.2.2.2.2.1, ?_, hnorm, ?_⟩
  · exact hdx.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hPC hE.le)
  · exact (norm_gradient_log_le (hreg.differentiable (by norm_num) x) hdx.2.2.2.2.1).trans hnorm
end KPZInvariance
