module

public import KPZInvariance.Mollified.DirectionalScalar

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace KPZInvariance

/-- The actual Gaussian residual has the common full-measure good set
constructed in [BI-5.2]. -/
theorem polymer_residual_good_set {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Encodable ι] [Encodable κ]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (bW : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (b : HilbertBasis κ ℝ PolymerGaussianSpace)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P] fun ω => S.B ω y)
    (hζiso : GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)))
    (hindep : IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (g : {g : PolymerGaussianSpace // g ≠ 0}) (M : ℝ)
    (hc : ∀ X, |polymerShiftCoefficient φ ε s T g.1 X| ≤ M)
    (f : SpatialTestFunction) (x₁ : ℝ) :
    let V := polymerGaussianProcess S ζ
    let ρ := GaussianAnalysis.gaussianResidualWithAux V g (fun _ : Ω => ())
    let d := fun X => polymerShiftCoefficient φ ε s T g.1 X / ‖g.1‖
    let E := residualPolymerGoodSet ν T (residualPathWeight b φ ε s T) d f x₁
    MeasurableSet E ∧ (∀ᵐ r ∂P.map ρ, r ∈ E) := by
  intro V ρ d E
  have hV := polymer_gaussian_process_isonormal_provider P S ζ hζiso hindep
  have hρ : Measurable ρ := ((hV.direction_decomposition_provider P V g).2.2.1).prodMk measurable_const
  have hK : Continuous (polymerLogKernel φ ε s T) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp
      ((pathKernel_continuity_provider φ ε s T).2.2.1.prodMk
        (((φ.intervalTest_properties_provider ε).1.continuous).comp (continuous_eval_const _)))
  have md : Measurable d := (hK.inner continuous_const).measurable.div_const _
  have hd : ∀ X, |d X| ≤ M / ‖g.1‖ := by
    intro X
    change |polymerShiftCoefficient φ ε s T g.1 X / ‖g.1‖| ≤ _
    rw [abs_div, abs_norm]
    exact div_le_div_of_nonneg_right (hc X) (norm_nonneg _)
  obtain ⟨Z, mZ, _, hz⟩ := exists_mollifiedPartition_c1_provider P S bW φ ε hε s T hT ν
  have hr := residual_partition_reconstruction P S bW b ζ hζ hζiso hindep φ ε s T ν g
  have hversion (x : ℝ) : (fun ω => shiftedPathPartition (referencePathLaw ν T x)
      (fun X => residualPathWeight b φ ε s T X (ρ ω)) d (V (GaussianAnalysis.unitDirection g) ω))
      =ᵐ[P] fun ω => ENNReal.ofReal ((Z ω).1 x) := by
    filter_upwards [hr x, hz x] with ω hr hz
    rw [hr, (hz.2 hz.1).2.1, ENNReal.ofReal_toReal hz.1.2.ne]
  exact residual_good_of_partition_versions P ν T (residualPathWeight b φ ε s T)
    (measurable_residual_weight b φ ε s T) (fun _ _ => Real.exp_pos _)
    d md (M / ‖g.1‖) hd f x₁ ρ hρ (V (GaussianAnalysis.unitDirection g)) (hV.1 _) Z mZ hversion

/-- Bounded insertions have jointly measurable bounded versions of their
normalized means; this supplies the mean representative in [BI-5.2]. -/
theorem exists_bounded_path_mean {J Ω : Type*} [MeasurableSpace J] [MeasurableSpace Ω]
    (P : Measure Ω) (ν : StandardWienerLaw) (T : ℝ≥0)
    (L : C(Icc (0 : ℝ) (T : ℝ), ℝ) → Ω → ℝ)
    (mL : Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => L z.1 z.2))
    (pL : ∀ X ω, 0 < L X ω) (Z : Ω → PositiveProfile) (mZ : Measurable Z)
    (hZ : ∀ x, ∀ᵐ ω ∂P, Integrable (fun X => L X ω) (referencePathLaw ν T x) ∧
      (Z ω).1 x = ∫ X, L X ω ∂referencePathLaw ν T x)
    (c : J → C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ)
    (mc : Measurable (fun z : J × C(Icc (0 : ℝ) (T : ℝ), ℝ) => c z.1 z.2))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ j X, |c j X| ≤ M) :
    ∃ A : J × ℝ × Ω → ℝ, Measurable A ∧ (∀ j x ω, |A (j, x, ω)| ≤ M) ∧
      ∀ j x, ∀ᵐ ω ∂P,
        Integrable (fun X => c j X * L X ω) (referencePathLaw ν T x) ∧
        A (j, x, ω) = (∫ X, c j X * L X ω ∂referencePathLaw ν T x) / (Z ω).1 x := by
  let N := fun q : J × ℝ × Ω => (∫ X, c q.1 X * L X q.2.2 ∂referencePathLaw ν T q.2.1)
  have mn₀ := integral_referencePathLaw_measurable T ν
    (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × (J × Ω) => c q.2.1 q.1 * L q.1 q.2.2)
    ((mc.comp (measurable_snd.fst.prodMk measurable_fst)).mul
      (mL.comp (measurable_fst.prodMk measurable_snd.snd)))
  have mn : Measurable N := mn₀.comp
    (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  have mz : Measurable (fun q : J × ℝ × Ω => (Z q.2.2).1 q.2.1) :=
    continuous_eval.measurable.comp
      (((measurable_subtype_coe.comp mZ).comp measurable_snd.snd).prodMk measurable_snd.fst)
  let A := fun q => max (-M) (min M (N q / (Z q.2.2).1 q.2.1))
  have ma : Measurable A := measurable_const.max (measurable_const.min (mn.div mz))
  have ba (q : J × ℝ × Ω) : |A q| ≤ M := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by linarith only [hM0]) (min_le_left _ _)⟩
  refine ⟨A, ma, fun j x ω => ba (j, x, ω), ?_⟩
  intro j x
  filter_upwards [hZ x] with ω hz
  have mcj : Measurable (c j) := mc.comp measurable_prodMk_left
  have hi := hz.1.bdd_mul mcj.aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => by simpa only [Real.norm_eq_abs] using hM j X)
  have hb : |N (j, x, ω)| ≤ M * (Z ω).1 x := by
    have hb := norm_integral_le_of_norm_le (hz.1.const_mul M)
      (Filter.Eventually.of_forall fun X => show ‖c j X * L X ω‖ ≤ M * L X ω from by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pL X ω)]
        exact mul_le_mul_of_nonneg_right (hM j X) (pL X ω).le)
    simpa only [N, Real.norm_eq_abs, integral_const_mul, ← hz.2] using hb
  have hb' : |N (j, x, ω) / (Z ω).1 x| ≤ M := by
    rw [abs_div, abs_of_pos ((Z ω).2 x)]
    exact (div_le_iff₀ ((Z ω).2 x)).mpr hb
  refine ⟨hi, ?_⟩
  change max (-M) (min M (N (j, x, ω) / (Z ω).1 x)) = N (j, x, ω) / (Z ω).1 x
  rw [min_eq_right (abs_le.mp hb').2, max_eq_right (abs_le.mp hb').1]

/-- Chain and normalization derivatives for the scalar representative in
[BI-5.2], after the positive finite shift calculus. -/
theorem scalar_normalized_weight_hasDerivAt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (L c : X → ℝ) (mL : Measurable L)
    (pL : ∀ x, 0 < L x) (hL : Integrable L μ) (mc : Measurable c)
    (M : ℝ) (hM : ∀ x, |c x| ≤ M) (F Y q : ℝ → ℝ) (hF : ContDiff ℝ 1 F)
    (a Y' : ℝ) (hY : HasDerivAt Y Y' a) (X₁ : X)
    (hq : ∀ b, q b = F (Y b) * shiftedPathWeight L c b X₁ /
      (shiftedPathPartition μ L c b).toReal) :
    Integrable (fun x => c x * shiftedPathWeight L c a x /
      (shiftedPathPartition μ L c a).toReal) μ ∧
    HasDerivAt q
      ((deriv F (Y a) * Y' + F (Y a) * (c X₁ -
        (∫ x, c x * shiftedPathWeight L c a x / (shiftedPathPartition μ L c a).toReal ∂μ))) *
          (shiftedPathWeight L c a X₁ / (shiftedPathPartition μ L c a).toReal)) a := by
  obtain ⟨_, _, _, _, _, _, hp⟩ :=
    (shifted_partition_log_density_derivatives_provider μ L c mL pL hL mc M hM).2.2.2 a
  have hi := (shifted_partition_log_density_derivatives_provider μ L c mL pL hL mc M hM).2.2.2 a |>.2.2.1
  refine ⟨hi, ?_⟩
  have heq : q = fun b => F (Y b) *
      (shiftedPathWeight L c b X₁ / (shiftedPathPartition μ L c b).toReal) := by
    funext b
    exact (hq b).trans (mul_div_assoc _ _ _)
  rw [heq]
  have hdF : HasDerivAt (fun b => F (Y b)) (deriv F (Y a) * Y') a :=
    ((hF.differentiable (by norm_num) (Y a)).hasDerivAt).comp a hY
  convert hdF.mul (hp X₁).2.2.2.2 using 1
  ring

/-- Fourth moments control a Gaussian-coordinate insertion times a normalized
frozen-path weight, the fixed-path absolute-integrability step of [BI-5.2]. -/
theorem integrable_coordinate_ratio {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L H Z : Ω → ℝ) (mL : Measurable L) (mH : Measurable H)
    (mZ : Measurable Z) (pZ : ∀ ω, 0 < Z ω)
    (hL₂ : Integrable (fun ω => L ω ^ 2) P) (hL₄ : Integrable (fun ω => L ω ^ 4) P)
    (hH₄ : Integrable (fun ω => H ω ^ 4) P) (hZ : Integrable (fun ω => Z ω ^ (-2 : ℝ)) P) :
    Integrable (fun ω => L ω / Z ω) P ∧ Integrable (fun ω => H ω * (L ω / Z ω)) P := by
  have hN : Integrable (fun ω => (H ω * L ω) ^ 2) P := by
    apply (hH₄.add hL₄).mono' ((mH.mul mL).pow_const 2).aestronglyMeasurable
    filter_upwards with ω
    change ‖(H ω * L ω) ^ 2‖ ≤ H ω ^ 4 + L ω ^ 4
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (H ω ^ 2 - L ω ^ 2), sq_nonneg (H ω * L ω)]
  refine ⟨integrable_ratio_of_square_moments P L Z mL mZ pZ hL₂ hZ, ?_⟩
  simpa only [mul_div_assoc] using
    integrable_ratio_of_square_moments P (fun ω => H ω * L ω) Z (mH.mul mL) mZ pZ hN hZ

/-- A good set containing almost every point of the test's support does
not change its absolutely integrable pairing; this is the domain restriction
step in [BI-5.2]. -/
theorem setIntegral_mul_eq_of_ae_support {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f h : X → ℝ) (V : Set X) (mV : MeasurableSet V)
    (ms : MeasurableSet (Function.support f)) (hi : Integrable (fun x => f x * h x) μ)
    (hg : ∀ᵐ x ∂μ.restrict (Function.support f), x ∈ V) :
    IntegrableOn (fun x => f x * h x) V μ ∧
      (∫ x in V, f x * h x ∂μ) = ∫ x, f x * h x ∂μ := by
  refine ⟨hi.integrableOn, ?_⟩
  have ha := (ae_restrict_iff' ms).mp hg
  rw [← integral_indicator mV]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  by_cases hv : x ∈ V
  · exact indicator_of_mem hv _
  · have hf : f x = 0 := by
      by_contra hn
      exact hv (hx hn)
    rw [indicator_of_notMem hv, hf, zero_mul]

/-- A partition version identifies the residual pairing with the positive
profile pairing, using fixed-test Fubini and the good support in [BI-5.2]. -/
theorem residual_pairing_version_ae {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    (P : Measure Ω) [SFinite P] (ν : StandardWienerLaw) (T : ℝ≥0)
    (L₀ : C(Icc (0 : ℝ) (T : ℝ), ℝ) → R → ℝ)
    (mL₀ : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × R => L₀ q.1 q.2))
    (c : C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ) (mc : Measurable c)
    (f : SpatialTestFunction) (x₁ : ℝ) (ρ : Ω → R) (mρ : Measurable ρ)
    (B : Ω → ℝ) (mB : Measurable B) (Z : Ω → PositiveProfile) (mZ : Measurable Z)
    (hZ : ∀ x, (fun ω => shiftedPathPartition (referencePathLaw ν T x)
      (fun X => L₀ X (ρ ω)) c (B ω)) =ᵐ[P] fun ω => ENNReal.ofReal ((Z ω).1 x))
    (Y : ℝ × residualPolymerGoodSet ν T L₀ c f x₁ → ℝ)
    (hY : ∀ a r, Y (a, r) = -(∫ x in residualPositiveStarts ν T L₀ c 0 r.1,
      deriv f.1 x * Real.log (shiftedPathPartition (referencePathLaw ν T x)
        (fun X => L₀ X r.1) c a).toReal)) :
    ∀ᵐ ω ∂P, ∀ hr : ρ ω ∈ residualPolymerGoodSet ν T L₀ c f x₁,
      Y (B ω, ⟨ρ ω, hr⟩) = slopePairing f (Z ω) := by
  have mw : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      shiftedPathWeight (fun X => L₀ X (ρ q.2)) c (B q.2) q.1) :=
    (mL₀.comp (measurable_fst.prodMk (mρ.comp measurable_snd))).mul
      (((mB.comp measurable_snd).mul (mc.comp measurable_fst)).exp)
  have mp := lintegral_referencePathLaw_measurable T ν _ mw.ennreal_ofReal
  have mz : Measurable (fun q : ℝ × Ω => ENNReal.ofReal ((Z q.2).1 q.1)) :=
    (continuous_eval.measurable.comp
      (((measurable_subtype_coe.comp mZ).comp measurable_snd).prodMk measurable_fst)).ennreal_ofReal
  have hset := measurableSet_eq_fun mp mz
  have hall := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := P) hset).mp
    (Filter.Eventually.of_forall hZ)
  filter_upwards [hall] with ω hw
  intro hr
  have mz₀ := lintegral_referencePathLaw_measurable T ν
    (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × R => ENNReal.ofReal (L₀ q.1 q.2)) mL₀.ennreal_ofReal
  have ms : MeasurableSet (residualPositiveStarts ν T L₀ c 0 (ρ ω)) := by
    have mh : Measurable (fun x => ∫⁻ X, ENNReal.ofReal (L₀ X (ρ ω)) ∂referencePathLaw ν T x) :=
      mz₀.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ => ρ ω)))
    have mh' : Measurable (fun x => shiftedPathPartition (referencePathLaw ν T x)
        (fun X => L₀ X (ρ ω)) c 0) := by
      simpa only [shiftedPathPartition, shiftedPathWeight, zero_mul, Real.exp_zero, mul_one,
        Function.comp_apply, id_eq] using mh
    exact (measurableSet_lt measurable_const mh').inter (measurableSet_lt mh' measurable_const)
  rw [hY]
  unfold slopePairing
  congr 1
  calc
    _ = ∫ x in residualPositiveStarts ν T L₀ c 0 (ρ ω), deriv f.1 x * Real.log ((Z ω).1 x) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hw] with x hx
      rw [hx, ENNReal.toReal_ofReal ((Z ω).2 x).le]
    _ = ∫ x, deriv f.1 x * Real.log ((Z ω).1 x) :=
      (setIntegral_mul_eq_of_ae_support volume (deriv f.1) (fun x => Real.log ((Z ω).1 x)) _ ms
        (measurableSet_support (f.2.1.continuous_deriv (by simp)).measurable)
        (slopePairing_integrable_provider f (Z ω)) hr.2.1).2

/-- The frozen-path density and a Gaussian-coordinate insertion times that
density are absolutely integrable, by the moments in [BI-5.2]. -/
theorem frozen_path_coordinate_products_integrable {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x : ℝ)
    (Z : Ω → PositiveProfile) (mZ : Measurable Z)
    (hz : ∀ᵐ ω ∂P, (Z ω).1 x = (mollifiedPartition S b φ ε s T ν x ω).toReal)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (H : Ω → ℝ) (mH : Measurable H) (hH : HasGaussianLaw H P) :
    Integrable (fun ω => pathWeight S b φ ε s T X ω / (Z ω).1 x) P ∧
      Integrable (fun ω => H ω * (pathWeight S b φ ε s T X ω / (Z ω).1 x)) P := by
  have mw : Measurable (fun ω => pathWeight S b φ ε s T X ω) :=
    (pathWeight_joint_provider P S b φ ε s T).2.2.2.1.comp
      (f := fun ω : Ω => (X, ω)) measurable_prodMk_left
  have mz : Measurable (fun ω => (Z ω).1 x) :=
    (ContinuousMap.measurable_eval x).comp
      (f := fun ω : Ω => (Z ω).1) (measurable_subtype_coe.comp mZ)
  have hiH : Integrable (fun ω => ‖H ω‖ ^ 4) P :=
    (hH.memLp (p := 4) (by norm_num)).integrable_norm_pow'
  apply integrable_coordinate_ratio P _ H _ mw mH mz (fun ω => (Z ω).2 x)
  · simpa only [Real.rpow_ofNat] using (pathWeight_moment_provider P S b φ ε hε s T hT 2 X).1
  · simpa only [Real.rpow_ofNat] using (pathWeight_moment_provider P S b φ ε hε s T hT 4 X).1
  · simpa only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs] using hiH
  · exact profile_inverse_square_integrable P S b φ ε hε s T hT ν x Z hz

/-- Sectionwise agreement of measurable weights transfers their integrable
path averages, the weighted Fubini step of [BI-5.2]. -/
theorem integral_versions_ae {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) [SFinite μ] (P : Measure Ω) [SFinite P]
    (F G : X × Ω → ℝ) (mF : Measurable F) (mG : Measurable G)
    (heq : ∀ x, (fun ω => F (x, ω)) =ᵐ[P] fun ω => G (x, ω))
    (hG : ∀ᵐ ω ∂P, Integrable (fun x => G (x, ω)) μ) :
    ∀ᵐ ω ∂P, Integrable (fun x => F (x, ω)) μ ∧
      Integrable (fun x => G (x, ω)) μ ∧
      (∫ x, F (x, ω) ∂μ) = ∫ x, G (x, ω) ∂μ := by
  have hset := measurableSet_eq_fun mF mG
  have hall := (Measure.ae_ae_comm (μ := μ) (ν := P) hset).mp (Filter.Eventually.of_forall heq)
  filter_upwards [hall, hG] with ω he hi
  have he' : (fun x => F (x, ω)) =ᵐ[μ] fun x => G (x, ω) := he
  exact ⟨hi.congr he'.symm, hi, integral_congr_ae he'⟩

/-- Bounded inserted residual weights reconstruct the original inserted
path averages by Fubini, as used to identify the derivative in [BI-5.2]. -/
theorem residual_inserted_partition_reconstruction {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Encodable ι] [Encodable κ]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (bW : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (b : HilbertBasis κ ℝ PolymerGaussianSpace)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P] fun ω => S.B ω y)
    (hζiso : GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)))
    (hindep : IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (g : {g : PolymerGaussianSpace // g ≠ 0}) (M : ℝ)
    (hc : ∀ X, |polymerShiftCoefficient φ ε s T g.1 X| ≤ M) :
    let V := polymerGaussianProcess S ζ
    let ρ := GaussianAnalysis.gaussianResidualWithAux V g (fun _ : Ω => ())
    let d := fun X => polymerShiftCoefficient φ ε s T g.1 X / ‖g.1‖
    let L := fun X ω => shiftedPathWeight (fun X => residualPathWeight b φ ε s T X (ρ ω))
      d (V (GaussianAnalysis.unitDirection g) ω) X
    ∀ x, ∀ᵐ ω ∂P,
      Integrable (fun X => L X ω) (referencePathLaw ν T x) ∧
      Integrable (fun X => d X * L X ω) (referencePathLaw ν T x) ∧
      Integrable (fun X => d X * pathWeight S bW φ ε s T X ω) (referencePathLaw ν T x) ∧
      (∫ X, d X * L X ω ∂referencePathLaw ν T x) =
        ∫ X, d X * pathWeight S bW φ ε s T X ω ∂referencePathLaw ν T x := by
  intro V ρ d L
  have hV := polymer_gaussian_process_isonormal_provider P S ζ hζiso hindep
  have hρ : Measurable ρ := ((hV.direction_decomposition_provider P V g).2.2.1).prodMk measurable_const
  have hK : Continuous (polymerLogKernel φ ε s T) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp
      ((pathKernel_continuity_provider φ ε s T).2.2.1.prodMk
        (((φ.intervalTest_properties_provider ε).1.continuous).comp (continuous_eval_const _)))
  have md : Measurable d := (hK.inner continuous_const).measurable.div_const _
  have bd (X) : |d X| ≤ M / ‖g.1‖ := by
    change |polymerShiftCoefficient φ ε s T g.1 X / ‖g.1‖| ≤ _
    rw [abs_div, abs_norm]
    exact div_le_div_of_nonneg_right (hc X) (norm_nonneg _)
  have ml : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => L q.1 q.2) :=
    ((measurable_residual_weight b φ ε s T).comp
      (measurable_fst.prodMk (hρ.comp measurable_snd))).mul
      ((((hV.1 _).comp measurable_snd).mul (md.comp measurable_fst)).exp)
  have mw := (pathWeight_joint_provider P S bW φ ε s T).2.2.2.1
  have heq (X) : (fun ω => L X ω) =ᵐ[P] fun ω => pathWeight S bW φ ε s T X ω :=
    residual_path_weight_reconstruction_provider P S bW b ζ hζ hζiso hindep φ ε s T g X
  intro x
  have : IsProbabilityMeasure (referencePathLaw ν T x) := by unfold referencePathLaw; infer_instance
  have hi : ∀ᵐ ω ∂P, Integrable (fun X => pathWeight S bW φ ε s T X ω) (referencePathLaw ν T x) :=
    ((mollifiedPartition_domain_ae_provider P S bW φ ε hε s T hT ν).2 x).2.1.mono
      fun ω hω => (polymerLaw_probability_provider P S bW φ ε s T ν x ⟨ω, hω⟩).1
  have hid := hi.mono fun ω hω => hω.bdd_mul md.aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => by simpa only [Real.norm_eq_abs] using bd X)
  have h₁ := integral_versions_ae (referencePathLaw ν T x) P _ _ ml mw heq hi
  have h₂ := integral_versions_ae (referencePathLaw ν T x) P
    (fun q => d q.1 * L q.1 q.2) (fun q => d q.1 * pathWeight S bW φ ε s T q.1 q.2)
    ((md.comp measurable_fst).mul ml) ((md.comp measurable_fst).mul mw)
    (fun X => (heq X).mono fun ω hω => congrArg (fun t => d X * t) hω) hid
  filter_upwards [h₁, h₂] with ω h₁ h₂
  exact ⟨h₁.1, h₂.1, h₂.2.1, h₂.2.2⟩

/-- The measurable residual normalized mean agrees with a given original
mean version at each fixed start; this identifies the derivative in [BI-5.2]. -/
theorem residual_normalized_mean_version {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Encodable ι] [Encodable κ]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (bW : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (b : HilbertBasis κ ℝ PolymerGaussianSpace)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P] fun ω => S.B ω y)
    (hζiso : GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)))
    (hindep : IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (g : {g : PolymerGaussianSpace // g ≠ 0}) (M : ℝ)
    (hc : ∀ X, |polymerShiftCoefficient φ ε s T g.1 X| ≤ M)
    (Z : Ω → PositiveProfile) (hz : ∀ x, ∀ᵐ ω ∂P,
      (Z ω).1 x = (mollifiedPartition S bW φ ε s T ν x ω).toReal)
    (A : ℝ → Ω → ℝ) (ha : ∀ x, ∀ᵐ ω ∂P,
      Integrable (fun X => polymerShiftCoefficient φ ε s T g.1 X * pathWeight S bW φ ε s T X ω)
        (referencePathLaw ν T x) ∧
      A x ω = (∫ X, polymerShiftCoefficient φ ε s T g.1 X * pathWeight S bW φ ε s T X ω
        ∂referencePathLaw ν T x) / (Z ω).1 x) :
    let V := polymerGaussianProcess S ζ
    let ρ := GaussianAnalysis.gaussianResidualWithAux V g (fun _ : Ω => ())
    let d := fun X => polymerShiftCoefficient φ ε s T g.1 X / ‖g.1‖
    let L := fun X ω => shiftedPathWeight (fun X => residualPathWeight b φ ε s T X (ρ ω))
      d (V (GaussianAnalysis.unitDirection g) ω) X
    let R := fun q : ℝ × Ω => ∫ X, d X * L X q.2 /
      (shiftedPathPartition (referencePathLaw ν T q.1) (fun X => residualPathWeight b φ ε s T X (ρ q.2))
        d (V (GaussianAnalysis.unitDirection g) q.2)).toReal ∂referencePathLaw ν T q.1
    Measurable R ∧ ∀ x, ∀ᵐ ω ∂P,
      Integrable (fun X => d X * L X ω /
        (shiftedPathPartition (referencePathLaw ν T x) (fun X => residualPathWeight b φ ε s T X (ρ ω))
          d (V (GaussianAnalysis.unitDirection g) ω)).toReal) (referencePathLaw ν T x) ∧
      R (x, ω) = A x ω / ‖g.1‖ := by
  intro V ρ d L R
  have hV := polymer_gaussian_process_isonormal_provider P S ζ hζiso hindep
  have hρ : Measurable ρ := ((hV.direction_decomposition_provider P V g).2.2.1).prodMk measurable_const
  have hK : Continuous (polymerLogKernel φ ε s T) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp ((pathKernel_continuity_provider φ ε s T).2.2.1.prodMk
      (((φ.intervalTest_properties_provider ε).1.continuous).comp (continuous_eval_const _)))
  have md : Measurable d := (hK.inner continuous_const).measurable.div_const _
  have ml : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => L q.1 q.2) :=
    ((measurable_residual_weight b φ ε s T).comp (measurable_fst.prodMk (hρ.comp measurable_snd))).mul
      ((((hV.1 _).comp measurable_snd).mul (md.comp measurable_fst)).exp)
  have mn := integral_referencePathLaw_measurable T ν _ ((md.comp measurable_fst).mul ml)
  have mp := lintegral_referencePathLaw_measurable T ν _ ml.ennreal_ofReal
  have heq : R = fun q => (∫ X, d X * L X q.2 ∂referencePathLaw ν T q.1) /
      (∫⁻ X, ENNReal.ofReal (L X q.2) ∂referencePathLaw ν T q.1).toReal :=
    funext fun q => integral_div _ _
  refine ⟨heq.symm ▸ mn.div mp.ennreal_toReal, ?_⟩
  intro x
  have hi := residual_inserted_partition_reconstruction P S bW b ζ hζ hζiso hindep φ ε hε s T hT ν g M hc x
  have hp := residual_partition_reconstruction P S bW b ζ hζ hζiso hindep φ ε s T ν g x
  filter_upwards [hi, hp, hz x, ha x] with ω hi hp hz ha
  refine ⟨hi.2.1.div_const _, ?_⟩
  have hn : (∫ X, d X * pathWeight S bW φ ε s T X ω ∂referencePathLaw ν T x) =
      (∫ X, polymerShiftCoefficient φ ε s T g.1 X * pathWeight S bW φ ε s T X ω
        ∂referencePathLaw ν T x) / ‖g.1‖ := by
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards with X
    dsimp only [d]
    ring
  change (∫ X, d X * L X ω / _ ∂referencePathLaw ν T x) = _
  rw [integral_div, hi.2.2.2, hn, hp, ← hz, ha.2]
  ring

/-- The chain and normalization terms obey the uniform scalar bound of
[BI-5.2] once both normalized means are bounded. -/
theorem abs_chain_normalization_le (M B N F F' I c A D : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hF : |F| ≤ B) (hF' : |F'| ≤ B) (hI : |I| ≤ M * N)
    (hc : |c| ≤ M) (hA : |A| ≤ M) :
    |(F' * (-I) + F * (c - A)) * D| ≤ M * B * (N + 2) * D := by
  have h₁ : |F' * (-I)| ≤ B * (M * N) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul hF' hI (abs_nonneg _) hB
  have h₂ : |F * (c - A)| ≤ B * (2 * M) := by
    rw [abs_mul]
    apply mul_le_mul hF _ (abs_nonneg _) hB
    exact (abs_sub c A).trans (by linarith only [hc, hA])
  rw [abs_mul, abs_of_nonneg hD]
  apply mul_le_mul_of_nonneg_right _ hD
  calc
    _ ≤ |F' * (-I)| + |F * (c - A)| := abs_add_le _ _
    _ ≤ B * (M * N) + B * (2 * M) := add_le_add h₁ h₂
    _ = M * B * (N + 2) := by ring

end KPZInvariance
