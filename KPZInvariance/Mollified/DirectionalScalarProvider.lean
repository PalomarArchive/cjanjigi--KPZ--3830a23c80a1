module

public import KPZInvariance.Mollified.DirectionalSectionsAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace KPZInvariance

/-- The scalar representative and its directional derivative use the supplied
partition and bounded insertion versions on the same residual event; [BI-5.2]. -/
theorem polymer_directional_sections_of_versions {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Encodable ι] [Encodable κ]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (bW : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (b : HilbertBasis κ ℝ PolymerGaussianSpace)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
      fun ω => S.B ω y)
    (hζiso : GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)))
    (hindep : IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (g : {g : PolymerGaussianSpace // g ≠ 0}) (M : ℝ)
    (hc : ∀ X, |polymerShiftCoefficient φ ε s T g.1 X| ≤ M)
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F)
    (x₁ : ℝ) (X₁ : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hX₁ : X₁ ⟨0, le_rfl, T.2⟩ = x₁)
    (Z : Ω → PositiveProfile) (mZ : Measurable Z)
    (hz : ∀ x, ∀ᵐ ω ∂P, (Z ω).1 x = (mollifiedPartition S bW φ ε s T ν x ω).toReal)
    (hZdomain : ∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S bW φ ε s T ν x)
    (A : ℝ → Ω → ℝ) (mA : Measurable (fun z : ℝ × Ω => A z.1 z.2))
    (bA : ∀ x ω, |A x ω| ≤ M)
    (ha : ∀ x, ∀ᵐ ω ∂P,
      Integrable (fun X => polymerShiftCoefficient φ ε s T g.1 X * pathWeight S bW φ ε s T X ω)
        (referencePathLaw ν T x) ∧
      A x ω = (∫ X, polymerShiftCoefficient φ ε s T g.1 X * pathWeight S bW φ ε s T X ω
        ∂referencePathLaw ν T x) / (Z ω).1 x)
    (hAf : ∀ ω, Integrable (fun x => deriv f.1 x * A x ω)) :
    let V := polymerGaussianProcess S ζ
    let U := fun _ : Ω => ()
    let ρ := GaussianAnalysis.gaussianResidualWithAux V g U
    let c := polymerShiftCoefficient φ ε s T g.1
    let d := fun X => c X / ‖g.1‖
    let L₀ := residualPathWeight b φ ε s T
    let E := residualPolymerGoodSet ν T L₀ d f x₁
    Integrable (fun x => |deriv f.1 x|) ∧
    MeasurableSet E ∧ (∀ᵐ r ∂P.map ρ, r ∈ E) ∧
    ∃ (Q : Ω → ℝ)
      (Y : ℝ × E → ℝ) (q : ℝ × ((PolymerGaussianSpace → ℝ) × Unit) → ℝ),
      Measurable Q ∧ Measurable Y ∧ Measurable q ∧
      (∀ r : E, ContDiff ℝ 1 (fun a => Y (a, r)) ∧ ∀ a : ℝ,
        let V₀ := residualPositiveStarts ν T L₀ d 0 r.1
        residualPositiveStarts ν T L₀ d a r.1 = V₀ ∧
        IntegrableOn (fun x => deriv f.1 x * Real.log
          (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal)
          V₀ ∧
        Y (a, r) = -(∫ x in V₀, deriv f.1 x * Real.log
          (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal) ∧
        (∀ x ∈ V₀, Integrable (fun X => d X * shiftedPathWeight
          (fun X => L₀ X r.1) d a X /
          (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal)
            (referencePathLaw ν T x)) ∧
        IntegrableOn (fun x => deriv f.1 x *
          (∫ X, d X * shiftedPathWeight (fun X => L₀ X r.1) d a X /
            (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal
              ∂referencePathLaw ν T x)) V₀ ∧
        HasDerivAt (fun b => Y (b, r)) (-(∫ x in V₀, deriv f.1 x *
          (∫ X, d X * shiftedPathWeight (fun X => L₀ X r.1) d a X /
            (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal
              ∂referencePathLaw ν T x))) a ∧
        |deriv (fun b => Y (b, r)) a| ≤ M / ‖g.1‖ * ∫ x, |deriv f.1 x|) ∧
      (∀ (a : ℝ) (r : E), q (a, r.1) = F (Y (a, r)) *
        shiftedPathWeight (fun X => L₀ X r.1) d a X₁ /
          (shiftedPathPartition (referencePathLaw ν T x₁) (fun X => L₀ X r.1) d a).toReal) ∧
      (∀ a r, r ∉ E → q (a, r) = 0) ∧
      GaussianAnalysis.HasAEC1ScalarSections (P.map ρ) q ∧
      (∀ᵐ ω ∂P, ∀ hr : ρ ω ∈ E,
        Y (V (GaussianAnalysis.unitDirection g) ω, ⟨ρ ω, hr⟩) = slopePairing f (Z ω)) ∧
      (Q =ᵐ[P] fun ω => q (V (GaussianAnalysis.unitDirection g) ω, ρ ω)) ∧
      Integrable (fun ω => V g.1 ω * Q ω) P ∧
      Integrable (GaussianAnalysis.gaussianDirectionalDerivative V g U q) P ∧
      (∀ᵐ ω ∂P, ω ∈ polymerDomain S bW φ ε s T ν x₁ ∧
        Q ω = F (slopePairing f (Z ω)) * pathWeight S bW φ ε s T X₁ ω /
          (mollifiedPartition S bW φ ε s T ν x₁ ω).toReal ∧
        GaussianAnalysis.gaussianDirectionalDerivative V g U q ω =
          (deriv F (slopePairing f (Z ω)) * (-(∫ x, deriv f.1 x * A x ω)) +
            F (slopePairing f (Z ω)) * (c X₁ - A x₁ ω)) *
              (pathWeight S bW φ ε s T X₁ ω /
                (mollifiedPartition S bW φ ε s T ν x₁ ω).toReal)) ∧
      ∀ B : ℝ, (∀ y, |F y| ≤ B ∧ |deriv F y| ≤ B) →
        ∀ᵐ ω ∂P, |GaussianAnalysis.gaussianDirectionalDerivative V g U q ω| ≤
          M * B * ((∫ x, |deriv f.1 x|) + 2) *
            (pathWeight S bW φ ε s T X₁ ω /
              (mollifiedPartition S bW φ ε s T ν x₁ ω).toReal) := by
  -- Split the scalar Gaussian coordinate from the common residual.
  intro V U ρ c d L₀ E
  have hV : GaussianAnalysis.IsIsonormalProcess P V := polymer_gaussian_process_isonormal_provider P S ζ hζiso hindep
  have hρ : Measurable ρ := ((hV.direction_decomposition_provider P V g).2.2.1).prodMk measurable_const
  have hK : Continuous (polymerLogKernel φ ε s T) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp ((pathKernel_continuity_provider φ ε s T).2.2.1.prodMk
      (((φ.intervalTest_properties_provider ε).1.continuous).comp (continuous_eval_const _)))
  have mc : Measurable c := (hK.inner continuous_const).measurable
  have md : Measurable d := mc.div_const _
  have hn : 0 < ‖g.1‖ := norm_pos_iff.mpr g.2
  have bd (X) : |d X| ≤ M / ‖g.1‖ := by
    change |c X / ‖g.1‖| ≤ _
    rw [abs_div, abs_norm]
    exact div_le_div_of_nonneg_right (hc X) (norm_nonneg _)
  have mL₀ : Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × ((PolymerGaussianSpace → ℝ) × Unit) => L₀ z.1 z.2) :=
    measurable_residual_weight b φ ε s T
  have pL₀ (X r) : 0 < L₀ X r := Real.exp_pos _
  -- Reconstruct the supplied partition version at the actual scalar coordinate.
  have hp := residual_partition_reconstruction P S bW b ζ hζ hζiso hindep φ ε s T ν g
  have hv (x) : (fun ω => shiftedPathPartition (referencePathLaw ν T x)
      (fun X => L₀ X (ρ ω)) d (V (GaussianAnalysis.unitDirection g) ω)) =ᵐ[P]
      fun ω => ENNReal.ofReal ((Z ω).1 x) := by
    filter_upwards [hp x, hz x, hZdomain x] with ω hp hz hdom
    rw [hp, hz, ENNReal.ofReal_toReal hdom.2.ne]
  have hE := residual_good_of_partition_versions P ν T L₀ mL₀ pL₀ d md
    (M / ‖g.1‖) bd f (X₁ ⟨0, le_rfl, T.2⟩) ρ hρ
    (V (GaussianAnalysis.unitDirection g)) (hV.1 _) Z mZ hv
  rw [hX₁] at hE
  obtain ⟨Y, mY, hYeq, hYC⟩ := measurable_residual_pairing ν T L₀ mL₀ pL₀ d md (M / ‖g.1‖) bd f x₁
  obtain ⟨q, mq, hqeq, hqzero, hqC⟩ := measurable_residual_scalar_sections ν T L₀ mL₀ pL₀ d md
    (M / ‖g.1‖) bd f x₁ F hF.1 X₁ Y mY hYC
  have hYversion := residual_pairing_version_ae P ν T L₀ mL₀ d md f x₁ ρ hρ
    (V (GaussianAnalysis.unitDirection g)) (hV.1 _) Z mZ hv Y hYeq
  have hegood : ∀ᵐ ω ∂P, ρ ω ∈ E := (ae_map_iff hρ.aemeasurable hE.1).mp hE.2
  let Q : Ω → ℝ := fun ω => q (V (GaussianAnalysis.unitDirection g) ω, ρ ω)
  have mQ : Measurable Q := mq.comp ((hV.1 _).prodMk hρ)
  have hw := pathWeight_joint_provider P S bW φ ε s T
  have hf : Integrable (fun x => |deriv f.1 x|) :=
    ((f.2.1.continuous_deriv (by simp)).abs).integrable_of_hasCompactSupport f.2.2.deriv.abs
  -- Identify the scalar representative and control its coordinate product by moments.
  have hQraw : ∀ᵐ ω ∂P, Q ω = F (slopePairing f (Z ω)) * pathWeight S bW φ ε s T X₁ ω / (Z ω).1 x₁ := by
    filter_upwards [hegood, hYversion,
      residual_path_weight_reconstruction_provider P S bW b ζ hζ hζiso hindep φ ε s T g X₁, hv x₁]
      with ω he hy hw hp
    have hw' : shiftedPathWeight (fun X => L₀ X (ρ ω)) d (V (GaussianAnalysis.unitDirection g) ω) X₁ =
        pathWeight S bW φ ε s T X₁ ω := hw
    change q (V (GaussianAnalysis.unitDirection g) ω, ρ ω) = _
    rw [hqeq _ ⟨ρ ω, he⟩, hy he, hw', hp, ENNReal.toReal_ofReal ((Z ω).2 x₁).le]
  have mYZ := measurable_slopePairing_version f Z mZ
  obtain ⟨B, hB⟩ := hF.2
  have mFZ := hF.1.continuous.measurable.comp mYZ
  have hmom := frozen_path_coordinate_products_integrable P S bW φ ε hε s T hT ν x₁ Z mZ (hz x₁)
    X₁ (V g.1) (hV.1 _) (hV.2.1.hasGaussianLaw_eval _)
  have hGQ : Integrable (fun ω => V g.1 ω * Q ω) P := by
    have hi := hmom.2.bdd_mul mFZ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => (hB _).1)
    apply hi.congr
    filter_upwards [hQraw] with ω hω
    change F (slopePairing f (Z ω)) * (V g.1 ω * (pathWeight S bW φ ε s T X₁ ω / (Z ω).1 x₁)) = _
    rw [hω]
    ring
  -- The residual mean reconstructs the original mean at each spatial test.
  let Ls := fun X ω => shiftedPathWeight (fun X => L₀ X (ρ ω)) d (V (GaussianAnalysis.unitDirection g) ω) X
  let R := fun z : ℝ × Ω => ∫ X, d X * Ls X z.2 /
    (shiftedPathPartition (referencePathLaw ν T z.1) (fun X => L₀ X (ρ z.2)) d
      (V (GaussianAnalysis.unitDirection g) z.2)).toReal ∂referencePathLaw ν T z.1
  have hR := residual_normalized_mean_version P S bW b ζ hζ hζiso hindep φ ε hε s T hT ν g M hc Z hz A ha
  have mR : Measurable R := hR.1
  have hRa (x) : ∀ᵐ ω ∂P, R (x, ω) = A x ω / ‖g.1‖ := (hR.2 x).mono fun ω hω => hω.2
  have hRset := measurableSet_eq_fun mR (mA.div_const ‖g.1‖)
  have hRspace := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := P) hRset).mp
    (Filter.Eventually.of_forall hRa)
  have hySpec := residual_pairing_spec ν T L₀ mL₀ pL₀ d md (M / ‖g.1‖) bd f x₁ Y hYeq
  have hDY : ∀ᵐ ω ∂P, ∀ hr : ρ ω ∈ E,
      HasDerivAt (fun a => Y (a, ⟨ρ ω, hr⟩))
        (-(∫ x, deriv f.1 x * A x ω) / ‖g.1‖) (V (GaussianAnalysis.unitDirection g) ω) := by
    filter_upwards [hRspace] with ω hrs
    intro hr
    let r : E := ⟨ρ ω, hr⟩
    let W₀ := residualPositiveStarts ν T L₀ d 0 r.1
    have hd := ((hySpec r).2 (V (GaussianAnalysis.unitDirection g) ω)).2.2.2.2.2.1
    change HasDerivAt (fun a => Y (a, r)) (-(∫ x in W₀, deriv f.1 x * R (x, ω))) _ at hd
    have mp₀ := lintegral_referencePathLaw_measurable T ν
      (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Unit => ENNReal.ofReal (L₀ q.1 r.1))
      ((mL₀.comp (measurable_fst.prodMk measurable_const)).ennreal_ofReal)
    have ms : MeasurableSet W₀ := by
      have mpbase : Measurable (fun x => ∫⁻ X, ENNReal.ofReal (L₀ X r.1) ∂referencePathLaw ν T x) :=
        mp₀.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ => ())))
      have mp₀' : Measurable (fun x => shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d 0) := by
        simpa only [shiftedPathPartition, shiftedPathWeight, zero_mul, Real.exp_zero, mul_one]
          using mpbase
      exact (measurableSet_lt measurable_const mp₀').inter (measurableSet_lt mp₀' measurable_const)
    have heqi : (∫ x in W₀, deriv f.1 x * R (x, ω)) = (∫ x, deriv f.1 x * A x ω) / ‖g.1‖ := by
      calc
        _ = ∫ x in W₀, deriv f.1 x * (A x ω / ‖g.1‖) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_of_ae hrs] with x hx
          rw [hx]
        _ = ∫ x, deriv f.1 x * (A x ω / ‖g.1‖) :=
          (setIntegral_mul_eq_of_ae_support volume (deriv f.1) (fun x => A x ω / ‖g.1‖) W₀ ms
            (measurableSet_support (f.2.1.continuous_deriv (by simp)).measurable)
            (by simpa only [mul_div_assoc] using (hAf ω).div_const ‖g.1‖) r.2.2.1).2
        _ = (∫ x, deriv f.1 x * A x ω) / ‖g.1‖ := by simp only [← mul_div_assoc, integral_div]
    rw [heqi] at hd
    simpa only [neg_div] using hd
  -- Chain and quotient differentiation give the displayed directional formula.
  have hDformula : ∀ᵐ ω ∂P, GaussianAnalysis.gaussianDirectionalDerivative V g U q ω =
      (deriv F (slopePairing f (Z ω)) * (-(∫ x, deriv f.1 x * A x ω)) +
        F (slopePairing f (Z ω)) * (c X₁ - A x₁ ω)) *
          (pathWeight S bW φ ε s T X₁ ω / (Z ω).1 x₁) := by
    filter_upwards [hegood, hDY, hYversion, hRa x₁, hv x₁,
      residual_path_weight_reconstruction_provider P S bW b ζ hζ hζiso hindep φ ε s T g X₁]
      with ω he hdy hy hm hp hw
    let r : E := ⟨ρ ω, he⟩
    have : IsProbabilityMeasure (referencePathLaw ν T x₁) := by unfold referencePathLaw; infer_instance
    have ml : Measurable (fun X => L₀ X r.1) :=
      mL₀.comp (f := fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) => (X, r.1)) measurable_prodMk_right
    have hi : Integrable (fun X => L₀ X r.1) (referencePathLaw ν T x₁) := by
      apply (lintegral_ofReal_ne_top_iff_integrable ml.aestronglyMeasurable
        (Filter.Eventually.of_forall fun X => (pL₀ X r.1).le)).mp
      have hh := r.2.1.2.ne
      simpa only [shiftedPathPartition, shiftedPathWeight, zero_mul, Real.exp_zero, mul_one] using hh
    have hd := (scalar_normalized_weight_hasDerivAt (referencePathLaw ν T x₁)
      (fun X => L₀ X r.1) d ml (fun X => pL₀ X r.1) hi md (M / ‖g.1‖) bd F
      (fun a => Y (a, r)) (fun a => q (a, r.1)) hF.1 (V (GaussianAnalysis.unitDirection g) ω)
      (-(∫ x, deriv f.1 x * A x ω) / ‖g.1‖) (hdy he) X₁ (fun a => hqeq a r)).2
    have hs := GaussianAnalysis.scalarSectionDerivative_eq_of_hasDerivAt_provider q
      (V (GaussianAnalysis.unitDirection g) ω) (ρ ω) _ hd
    change ‖g.1‖ * GaussianAnalysis.scalarSectionDerivative q
      (V (GaussianAnalysis.unitDirection g) ω, ρ ω) = _
    rw [hs]
    have hm' : (∫ X, d X * shiftedPathWeight (fun X => L₀ X (ρ ω)) d
        (V (GaussianAnalysis.unitDirection g) ω) X /
        (shiftedPathPartition (referencePathLaw ν T x₁) (fun X => L₀ X (ρ ω)) d
          (V (GaussianAnalysis.unitDirection g) ω)).toReal ∂referencePathLaw ν T x₁) = A x₁ ω / ‖g.1‖ := hm
    have hw' : shiftedPathWeight (fun X => L₀ X (ρ ω)) d (V (GaussianAnalysis.unitDirection g) ω) X₁ =
        pathWeight S bW φ ε s T X₁ ω := hw
    have hp' : (shiftedPathPartition (referencePathLaw ν T x₁) (fun X => L₀ X (ρ ω)) d
        (V (GaussianAnalysis.unitDirection g) ω)).toReal = (Z ω).1 x₁ :=
      (congrArg ENNReal.toReal hp).trans (ENNReal.toReal_ofReal ((Z ω).2 x₁).le)
    rw [hy he, hm', hw', hp']
    dsimp only [d]
    field_simp [hn.ne', ((Z ω).2 x₁).ne']
  -- Uniform mean bounds dominate the derivative by the normalized density.
  have hIb (ω) : |∫ x, deriv f.1 x * A x ω| ≤ M * ∫ x, |deriv f.1 x| := by
    have h := norm_integral_le_of_norm_le (hf.const_mul M) (Filter.Eventually.of_forall fun x =>
      show ‖deriv f.1 x * A x ω‖ ≤ M * |deriv f.1 x| from by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (bA x ω) (abs_nonneg (deriv f.1 x)))
    simpa only [Real.norm_eq_abs, integral_const_mul] using h
  have hbD (B : ℝ) (hb : ∀ y, |F y| ≤ B ∧ |deriv F y| ≤ B) : ∀ᵐ ω ∂P,
      |GaussianAnalysis.gaussianDirectionalDerivative V g U q ω| ≤
        M * B * ((∫ x, |deriv f.1 x|) + 2) * (pathWeight S bW φ ε s T X₁ ω / (Z ω).1 x₁) := by
    filter_upwards [hDformula] with ω hd
    rw [hd]
    exact abs_chain_normalization_le _ _ _ _ _ _ _ _ _ ((abs_nonneg (F 0)).trans (hb 0).1)
      (div_nonneg (hw.2.2.2.2 X₁ ω).2.1.le ((Z ω).2 x₁).le)
      (hb _).1 (hb _).2 (hIb ω) (hc X₁) (bA x₁ ω)
  have mD : Measurable (GaussianAnalysis.gaussianDirectionalDerivative V g U q) :=
    measurable_const.mul ((GaussianAnalysis.measurable_scalarSectionDerivative_provider q mq).comp
      ((hV.1 _).prodMk hρ))
  have hDint : Integrable (GaussianAnalysis.gaussianDirectionalDerivative V g U q) P := by
    apply (hmom.1.const_mul (M * B * ((∫ x, |deriv f.1 x|) + 2))).mono' mD.aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hbD B (fun y => by simpa only [Real.norm_eq_abs] using hB y)
  refine ⟨hf, hE.1, hE.2, Q, Y, q, mQ, mY, mq, ?_, hqeq, hqzero, Filter.Eventually.of_forall hqC, hYversion,
    Filter.EventuallyEq.rfl, hGQ, hDint, ?_, ?_⟩
  · exact hySpec
  · filter_upwards [hz x₁, hZdomain x₁, hQraw, hDformula] with ω hz hdom hq hd
    refine ⟨hdom, ?_, ?_⟩
    · rw [← hz]
      exact hq
    · rw [← hz]
      exact hd
  · intro B hb
    filter_upwards [hbD B hb, hz x₁] with ω hd hz
    rwa [← hz]

/-- The common residual good set, measurable `C¹` scalar representative,
and both absolute-integrability hypotheses required by A4; [BI-5.2].
`A(x)` is a measurable version of `⟨c⟩_x`, while `Z` is K3's positive
profile version. Neither their existence nor the desired IBP domain is
assumed. The displayed directional derivative includes the chain and
normalization terms used by K5 and K6. -/
theorem exists_polymer_directional_sections_provider {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Encodable ι] [Encodable κ]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (bW : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (b : HilbertBasis κ ℝ PolymerGaussianSpace)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
      fun ω => S.B ω y)
    (hζiso : GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)))
    (hindep : IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (g : {g : PolymerGaussianSpace // g ≠ 0}) (M : ℝ)
    (hc : ∀ X, |polymerShiftCoefficient φ ε s T g.1 X| ≤ M)
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F)
    (x₁ : ℝ) (X₁ : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hX₁ : X₁ ⟨0, le_rfl, T.2⟩ = x₁) :
    let V := polymerGaussianProcess S ζ
    let U := fun _ : Ω => ()
    let ρ := GaussianAnalysis.gaussianResidualWithAux V g U
    let c := polymerShiftCoefficient φ ε s T g.1
    let d := fun X => c X / ‖g.1‖
    let L₀ := residualPathWeight b φ ε s T
    let E := residualPolymerGoodSet ν T L₀ d f x₁
    Integrable (fun x => |deriv f.1 x|) ∧
    MeasurableSet E ∧ (∀ᵐ r ∂P.map ρ, r ∈ E) ∧
    ∃ (Z : Ω → PositiveProfile) (A : ℝ → Ω → ℝ) (Q : Ω → ℝ)
      (Y : ℝ × E → ℝ) (q : ℝ × ((PolymerGaussianSpace → ℝ) × Unit) → ℝ),
      Measurable Z ∧ Measurable (fun z : ℝ × Ω => A z.1 z.2) ∧
      Measurable Q ∧ Measurable Y ∧ Measurable q ∧
      (∀ ω, ContDiff ℝ 1 (Z ω).1) ∧ (∀ x ω, |A x ω| ≤ M) ∧
      (∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S bW φ ε s T ν x ∧
        ∀ hω : ω ∈ polymerDomain S bW φ ε s T ν x,
          (Z ω).1 x = (mollifiedPartition S bW φ ε s T ν x ω).toReal ∧
          Integrable c (polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) ∧
          A x ω = ∫ X, c X ∂polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) ∧
      (∀ ω, Integrable (fun x => deriv f.1 x * A x ω)) ∧
      (∀ r : E, ContDiff ℝ 1 (fun a => Y (a, r)) ∧ ∀ a : ℝ,
        let V₀ := residualPositiveStarts ν T L₀ d 0 r.1
        residualPositiveStarts ν T L₀ d a r.1 = V₀ ∧
        IntegrableOn (fun x => deriv f.1 x * Real.log
          (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal)
          V₀ ∧
        Y (a, r) = -(∫ x in V₀, deriv f.1 x * Real.log
          (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal) ∧
        (∀ x ∈ V₀, Integrable (fun X => d X * shiftedPathWeight
          (fun X => L₀ X r.1) d a X /
          (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal)
            (referencePathLaw ν T x)) ∧
        IntegrableOn (fun x => deriv f.1 x *
          (∫ X, d X * shiftedPathWeight (fun X => L₀ X r.1) d a X /
            (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal
              ∂referencePathLaw ν T x)) V₀ ∧
        HasDerivAt (fun b => Y (b, r)) (-(∫ x in V₀, deriv f.1 x *
          (∫ X, d X * shiftedPathWeight (fun X => L₀ X r.1) d a X /
            (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal
              ∂referencePathLaw ν T x))) a ∧
        |deriv (fun b => Y (b, r)) a| ≤ M / ‖g.1‖ * ∫ x, |deriv f.1 x|) ∧
      (∀ (a : ℝ) (r : E), q (a, r.1) = F (Y (a, r)) *
        shiftedPathWeight (fun X => L₀ X r.1) d a X₁ /
          (shiftedPathPartition (referencePathLaw ν T x₁) (fun X => L₀ X r.1) d a).toReal) ∧
      (∀ a r, r ∉ E → q (a, r) = 0) ∧
      GaussianAnalysis.HasAEC1ScalarSections (P.map ρ) q ∧
      (∀ᵐ ω ∂P, ∀ hr : ρ ω ∈ E,
        Y (V (GaussianAnalysis.unitDirection g) ω, ⟨ρ ω, hr⟩) = slopePairing f (Z ω)) ∧
      (Q =ᵐ[P] fun ω => q (V (GaussianAnalysis.unitDirection g) ω, ρ ω)) ∧
      Integrable (fun ω => V g.1 ω * Q ω) P ∧
      Integrable (GaussianAnalysis.gaussianDirectionalDerivative V g U q) P ∧
      (∀ᵐ ω ∂P, ω ∈ polymerDomain S bW φ ε s T ν x₁ ∧
        Q ω = F (slopePairing f (Z ω)) * pathWeight S bW φ ε s T X₁ ω /
          (mollifiedPartition S bW φ ε s T ν x₁ ω).toReal ∧
        GaussianAnalysis.gaussianDirectionalDerivative V g U q ω =
          (deriv F (slopePairing f (Z ω)) * (-(∫ x, deriv f.1 x * A x ω)) +
            F (slopePairing f (Z ω)) * (c X₁ - A x₁ ω)) *
              (pathWeight S bW φ ε s T X₁ ω /
                (mollifiedPartition S bW φ ε s T ν x₁ ω).toReal)) ∧
      ∀ B : ℝ, (∀ y, |F y| ≤ B ∧ |deriv F y| ≤ B) →
        ∀ᵐ ω ∂P, |GaussianAnalysis.gaussianDirectionalDerivative V g U q ω| ≤
          M * B * ((∫ x, |deriv f.1 x|) + 2) *
            (pathWeight S bW φ ε s T X₁ ω /
              (mollifiedPartition S bW φ ε s T ν x₁ ω).toReal) := by
  intro V U ρ c d L₀ E
  -- Choose the positive partition and bounded insertion versions once.
  have hK : Continuous (polymerLogKernel φ ε s T) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp ((pathKernel_continuity_provider φ ε s T).2.2.1.prodMk
      (((φ.intervalTest_properties_provider ε).1.continuous).comp (continuous_eval_const _)))
  have mc : Measurable c := (hK.inner continuous_const).measurable
  have hM0 : 0 ≤ M := (abs_nonneg (c (ContinuousMap.const _ 0))).trans (hc _)
  obtain ⟨Z, mZ, hZsmooth, hZ⟩ := exists_mollifiedPartition_c1_provider P S bW φ ε hε s T hT ν
  have hz (x) : ∀ᵐ ω ∂P, (Z ω).1 x = (mollifiedPartition S bW φ ε s T ν x ω).toReal :=
    (hZ x).mono fun ω hω => (hω.2 hω.1).2.1
  have hzmass (x) : ∀ᵐ ω ∂P, Integrable (fun X => pathWeight S bW φ ε s T X ω)
      (referencePathLaw ν T x) ∧ (Z ω).1 x = ∫ X, pathWeight S bW φ ε s T X ω ∂referencePathLaw ν T x :=
    (hZ x).mono fun ω hω => ⟨(hω.2 hω.1).1, (hω.2 hω.1).2.1.trans
      (polymerLaw_probability_provider P S bW φ ε s T ν x ⟨ω, hω.1⟩).2.1.symm⟩
  have hw := pathWeight_joint_provider P S bW φ ε s T
  -- Choose a bounded measurable version of the normalized insertion mean.
  obtain ⟨A₀, mA₀, bA₀, ha₀⟩ := exists_bounded_path_mean P ν T
    (fun X ω => pathWeight S bW φ ε s T X ω) hw.2.2.2.1 (fun X ω => (hw.2.2.2.2 X ω).2.1)
    Z mZ hzmass (fun (_ : Unit) X => c X) (mc.comp measurable_snd) M hM0 (fun _ X => hc X)
  let A := fun x ω => A₀ ((), x, ω)
  have mA : Measurable (fun z : ℝ × Ω => A z.1 z.2) :=
    mA₀.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have bA (x ω) : |A x ω| ≤ M := bA₀ () x ω
  have ha (x) : ∀ᵐ ω ∂P, Integrable (fun X => c X * pathWeight S bW φ ε s T X ω)
      (referencePathLaw ν T x) ∧ A x ω = (∫ X, c X * pathWeight S bW φ ε s T X ω
        ∂referencePathLaw ν T x) / (Z ω).1 x := ha₀ () x
  have hf : Integrable (fun x => |deriv f.1 x|) :=
    ((f.2.1.continuous_deriv (by simp)).abs).integrable_of_hasCompactSupport f.2.2.deriv.abs
  have hAf (ω) : Integrable (fun x => deriv f.1 x * A x ω) := by
    apply (hf.const_mul M).mono'
      (((f.2.1.continuous_deriv (by simp)).measurable.mul
        (mA.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ => ω))))).aestronglyMeasurable)
    filter_upwards with x
    change |deriv f.1 x * A x ω| ≤ M * |deriv f.1 x|
    simpa only [abs_mul, mul_comm] using
      mul_le_mul_of_nonneg_left (bA x ω) (abs_nonneg (deriv f.1 x))
  have hApoly (x) : ∀ᵐ ω ∂P, ω ∈ polymerDomain S bW φ ε s T ν x ∧
      ∀ hω : ω ∈ polymerDomain S bW φ ε s T ν x,
        (Z ω).1 x = (mollifiedPartition S bW φ ε s T ν x ω).toReal ∧
        Integrable c (polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) ∧
        A x ω = ∫ X, c X ∂polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩ := by
    filter_upwards [hZ x, ha x] with ω hz ha
    refine ⟨hz.1, fun hω => ?_⟩
    have : IsProbabilityMeasure (polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) :=
      (polymerLaw_probability_provider P S bW φ ε s T ν x ⟨ω, hω⟩).2.2
    have hic : Integrable c (polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) :=
      Integrable.of_bound mc.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun X => by simpa only [Real.norm_eq_abs] using hc X)
    have hi := integral_withDensity_normalized (referencePathLaw ν T x)
      (fun X => pathWeight S bW φ ε s T X ω) c
      (hw.2.2.2.1.comp (f := fun X => (X, ω)) measurable_prodMk_right)
      (fun X => (hw.2.2.2.2 X ω).2.1.le) (mollifiedPartition S bW φ ε s T ν x ω) hω.1 hω.2 hic
    refine ⟨(hz.2 hω).2.1, hic, ?_⟩
    have himean : (∫ X, c X ∂polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) =
        (∫ X, pathWeight S bW φ ε s T X ω * c X ∂referencePathLaw ν T x) /
          (mollifiedPartition S bW φ ε s T ν x ω).toReal := hi.2
    rw [ha.2, (hz.2 hω).2.1, himean]
    congr 1
    apply integral_congr_ae
    filter_upwards with X
    ring
  obtain ⟨hf, hE, hEae, Q, Y, q, mQ, mY, mq, hrest⟩ :=
    polymer_directional_sections_of_versions P S bW b ζ hζ hζiso hindep φ ε hε s T hT ν
      g M hc f F hF x₁ X₁ hX₁ Z mZ hz
      (fun x => (hZ x).mono fun _ h => h.1) A mA bA ha hAf
  exact ⟨hf, hE, hEae, Z, A, Q, Y, q, mZ, mA, mQ, mY, mq, hZsmooth, bA, hApoly, hAf, hrest⟩

end KPZInvariance
