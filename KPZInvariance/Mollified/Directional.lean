module

public import KPZInvariance.Mollified.DirectionalJointAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace KPZInvariance

/-- The directional derivative has a jointly measurable, absolutely
integrable version for each of the two actual frozen-path directions;
[BI-5.2]. Uniform coefficient bounds are conclusions here. This supplies
the Fubini step for K5 and K6, including zero directions. -/
theorem polymer_directional_derivative_joint_integrable_provider {Ω ι κ : Type*}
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
    (noise : PolymerNoise)
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F)
    (x₁ : ℝ) :
    let V := polymerGaussianProcess S ζ
    let U := fun _ : Ω => ()
    let g := polymerInsertionDirection φ ε s T noise
    let c := fun X₁ X₂ => polymerShiftCoefficient φ ε s T (g X₁) X₂
    ∃ M : ℝ, 0 ≤ M ∧ (∀ X₁ X₂, |c X₁ X₂| ≤ M) ∧
    ∃ (Z : Ω → PositiveProfile)
      (A : C(Icc (0 : ℝ) (T : ℝ), ℝ) × ℝ × Ω → ℝ)
      (Q D : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω → ℝ),
      Measurable Z ∧ Measurable A ∧ Measurable Q ∧ Measurable D ∧
      (∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S bW φ ε s T ν x ∧
        (Z ω).1 x = (mollifiedPartition S bW φ ε s T ν x ω).toReal) ∧
      (∀ X₁ x ω, |A (X₁, x, ω)| ≤ M) ∧
      (∀ X₁ x, ∀ᵐ ω ∂P, ∀ hω : ω ∈ polymerDomain S bW φ ε s T ν x,
        Integrable (c X₁) (polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) ∧
        A (X₁, x, ω) = ∫ X₂, c X₁ X₂ ∂polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) ∧
      (∀ X₁ ω, Integrable (fun x => deriv f.1 x * A (X₁, x, ω))) ∧
      (∀ᵐ z ∂(referencePathLaw ν T x₁).prod P,
        z.2 ∈ polymerDomain S bW φ ε s T ν x₁ ∧
        Q z = F (slopePairing f (Z z.2)) * pathWeight S bW φ ε s T z.1 z.2 /
          (mollifiedPartition S bW φ ε s T ν x₁ z.2).toReal ∧
        D z = (deriv F (slopePairing f (Z z.2)) *
          (-(∫ x, deriv f.1 x * A (z.1, x, z.2))) +
          F (slopePairing f (Z z.2)) * (c z.1 z.1 - A (z.1, x₁, z.2))) *
            (pathWeight S bW φ ε s T z.1 z.2 /
              (mollifiedPartition S bW φ ε s T ν x₁ z.2).toReal)) ∧
      Integrable (fun z => GaussianAnalysis.basisSeriesRepresentative b V
        (g z.1) z.2 * Q z) ((referencePathLaw ν T x₁).prod P) ∧
      Integrable D ((referencePathLaw ν T x₁).prod P) ∧
      ∀ᵐ X₁ ∂referencePathLaw ν T x₁,
        (g X₁ = 0 → (fun ω => D (X₁, ω)) =ᵐ[P] 0) ∧
        ∀ h : g X₁ ≠ 0,
          ∃ q : ℝ × ((PolymerGaussianSpace → ℝ) × Unit) → ℝ,
            Measurable q ∧ GaussianAnalysis.HasAEC1ScalarSections
              (P.map (GaussianAnalysis.gaussianResidualWithAux V ⟨g X₁, h⟩ U)) q ∧
            ((fun ω => Q (X₁, ω)) =ᵐ[P] fun ω => q
              (V (GaussianAnalysis.unitDirection ⟨g X₁, h⟩) ω,
                GaussianAnalysis.gaussianResidualWithAux V ⟨g X₁, h⟩ U ω)) ∧
            (GaussianAnalysis.gaussianDirectionalDerivative V ⟨g X₁, h⟩ U q =ᵐ[P]
              fun ω => D (X₁, ω)) ∧
            Integrable (fun ω => V (g X₁) ω * Q (X₁, ω)) P ∧
            Integrable (GaussianAnalysis.gaussianDirectionalDerivative V ⟨g X₁, h⟩ U q) P := by
  intro V U g c
  let μ := referencePathLaw ν T x₁
  have : IsProbabilityMeasure μ := by unfold μ referencePathLaw; infer_instance
  have hV : GaussianAnalysis.IsIsonormalProcess P V := polymer_gaussian_process_isonormal_provider P S ζ hζiso hindep
  obtain ⟨hg, M, N, hM0, _, _, hc⟩ := polymer_insertion_direction_bounds_provider φ ε s T noise
  have hK : Continuous (polymerLogKernel φ ε s T) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp ((pathKernel_continuity_provider φ ε s T).2.2.1.prodMk
      (((φ.intervalTest_properties_provider ε).1.continuous).comp (continuous_eval_const _)))
  have mc : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) => c q.1 q.2) :=
    ((hK.comp continuous_snd).inner (hg.comp continuous_fst)).measurable
  obtain ⟨Z, Q, L, mZ, mQ, mL, hZ, hVersion, hiL, _, _, hiW, hiB⟩ :=
    polymer_directional_products_integrable_provider P S bW φ ε hε s T hT ν f F hF x₁
  have hw := pathWeight_joint_provider P S bW φ ε s T
  have hzmass (x) : ∀ᵐ ω ∂P, Integrable (fun X => pathWeight S bW φ ε s T X ω)
      (referencePathLaw ν T x) ∧ (Z ω).1 x = ∫ X, pathWeight S bW φ ε s T X ω ∂referencePathLaw ν T x :=
    (hZ x).mono fun ω hω => ⟨(polymerLaw_probability_provider P S bW φ ε s T ν x ⟨ω, hω.1⟩).1,
      hω.2.trans (polymerLaw_probability_provider P S bW φ ε s T ν x ⟨ω, hω.1⟩).2.1.symm⟩
  -- Construct jointly measurable bounded means and identify their polymer averages.
  obtain ⟨A, mA, bA, ha⟩ := exists_bounded_path_mean P ν T
    (fun X ω => pathWeight S bW φ ε s T X ω) hw.2.2.2.1 (fun X ω => (hw.2.2.2.2 X ω).2.1)
    Z mZ hzmass c mc M hM0 hc
  have hApoly (X₁ x) : ∀ᵐ ω ∂P, ∀ hω : ω ∈ polymerDomain S bW φ ε s T ν x,
      Integrable (c X₁) (polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) ∧
      A (X₁, x, ω) = ∫ X₂, c X₁ X₂ ∂polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩ := by
    filter_upwards [ha X₁ x, hZ x] with ω ha hz
    intro hω
    have : IsProbabilityMeasure (polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) :=
      (polymerLaw_probability_provider P S bW φ ε s T ν x ⟨ω, hω⟩).2.2
    have mc₁ : Measurable (c X₁) := mc.comp (f := fun X₂ => (X₁, X₂)) measurable_prodMk_left
    have hic : Integrable (c X₁) (polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) :=
      Integrable.of_bound mc₁.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun X₂ => by simpa only [Real.norm_eq_abs] using hc X₁ X₂)
    have hi := integral_withDensity_normalized (referencePathLaw ν T x)
      (fun X₂ => pathWeight S bW φ ε s T X₂ ω) (c X₁)
      (hw.2.2.2.1.comp (f := fun X₂ => (X₂, ω)) measurable_prodMk_right)
      (fun X₂ => (hw.2.2.2.2 X₂ ω).2.1.le) (mollifiedPartition S bW φ ε s T ν x ω) hω.1 hω.2 hic
    have himean : (∫ X₂, c X₁ X₂ ∂polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) =
        (∫ X₂, pathWeight S bW φ ε s T X₂ ω * c X₁ X₂ ∂referencePathLaw ν T x) /
          (mollifiedPartition S bW φ ε s T ν x ω).toReal := hi.2
    refine ⟨hic, ?_⟩
    rw [ha.2, hz.2, himean]
    congr 1
    apply integral_congr_ae
    filter_upwards with X₂
    ring
  have hf : Integrable (fun x => |deriv f.1 x|) :=
    ((f.2.1.continuous_deriv (by simp)).abs).integrable_of_hasCompactSupport f.2.2.deriv.abs
  have mAj (X₁) : Measurable (fun z : ℝ × Ω => A (X₁, z.1, z.2)) :=
    mA.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hAf (X₁ ω) : Integrable (fun x => deriv f.1 x * A (X₁, x, ω)) := by
    apply (hf.const_mul M).mono'
      (((f.2.1.continuous_deriv (by simp)).measurable.mul
        ((mAj X₁).comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ => ω))))).aestronglyMeasurable)
    filter_upwards with x
    change |deriv f.1 x * A (X₁, x, ω)| ≤ M * |deriv f.1 x|
    simpa only [abs_mul, mul_comm] using mul_le_mul_of_nonneg_left (bA X₁ x ω) (abs_nonneg (deriv f.1 x))
  -- Assemble the spatial mean and the joint chain-rule derivative.
  let I := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => ∫ x, deriv f.1 x * A (z.1, x, z.2)
  have mI : Measurable I := by
    have mi : Measurable (fun q : ℝ × (C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω) =>
        deriv f.1 q.1 * A (q.2.1, q.1, q.2.2)) :=
      ((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst).mul
        (mA.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)))
    exact mi.stronglyMeasurable.integral_prod_left'.measurable
  have mYZ := measurable_slopePairing_version f Z mZ
  let D := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
    (deriv F (slopePairing f (Z z.2)) * (-I z) +
      F (slopePairing f (Z z.2)) * (c z.1 z.1 - A (z.1, x₁, z.2))) * L z
  have mD : Measurable D :=
    ((((hF.1.continuous_deriv le_rfl).measurable.comp (mYZ.comp measurable_snd)).mul mI.neg).add
      ((hF.1.continuous.measurable.comp (mYZ.comp measurable_snd)).mul
        ((mc.comp (measurable_fst.prodMk measurable_fst)).sub
          (mA.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))))).mul mL
  -- Dominate the derivative by the density and use the established moment bounds.
  have hIb (X₁ ω) : |I (X₁, ω)| ≤ M * ∫ x, |deriv f.1 x| := by
    have h := norm_integral_le_of_norm_le (hf.const_mul M) (Filter.Eventually.of_forall fun x =>
      show ‖deriv f.1 x * A (X₁, x, ω)‖ ≤ M * |deriv f.1 x| from by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (bA X₁ x ω) (abs_nonneg (deriv f.1 x)))
    simpa only [I, Real.norm_eq_abs, integral_const_mul] using h
  obtain ⟨B, hB⟩ := hF.2
  have hDb (z) : |D z| ≤ M * B * ((∫ x, |deriv f.1 x|) + 2) * |L z| := by
    have h := abs_chain_normalization_le M B (∫ x, |deriv f.1 x|) (F (slopePairing f (Z z.2))) (deriv F (slopePairing f (Z z.2))) (I z) (c z.1 z.1) (A (z.1, x₁, z.2)) |L z|
      ((norm_nonneg (F 0)).trans (hB 0).1) (abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using (hB _).1)
      (by simpa only [Real.norm_eq_abs] using (hB _).2) (hIb z.1 z.2) (hc z.1 z.1) (bA z.1 x₁ z.2)
    simpa only [D, abs_mul, abs_abs] using h
  have hiD : Integrable D (μ.prod P) :=
    (hiL.abs.const_mul (M * B * ((∫ x, |deriv f.1 x|) + 2))).mono' mD.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hDb z)
  -- Transfer the Gaussian-coordinate moment bounds to the actual insertion process.
  let G := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => GaussianAnalysis.basisSeriesRepresentative b V (g z.1) z.2
  have mG : Measurable G := measurable_insertion_evaluation P V hV b g hg
  let H := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => match noise with
    | .forcing => GaussianAnalysis.basisSeriesRepresentative bW S.W (pathKernelDerivative φ ε s T z.1) z.2
    | .initialSlope => mollifiedSlope φ ε (S.B z.2) (z.1 ⟨T, T.2, le_rfl⟩)
  have mH : Measurable H := by
    cases noise with
    | forcing => exact hw.2.1
    | initialSlope =>
      have mb : Measurable S.B := aemeasurable_iff_measurable.mp S.brownian.aemeasurable_and_zero_provider.1
      exact (mollifiedSlope_joint_measurable φ ε).comp
        ((mb.comp measurable_snd).prodMk ((ContinuousMap.measurable_eval _).comp measurable_fst))
  have hiH : Integrable (fun z => H z * Q z) (μ.prod P) := by
    cases noise with
    | forcing => exact hiW
    | initialSlope => exact hiB
  have hset := measurableSet_eq_fun mG mH
  have hGeq : G =ᵐ[μ.prod P] H := (Measure.ae_prod_iff_ae_ae hset).mpr
    (Filter.Eventually.of_forall fun X => by
      have he := polymer_insertion_process_agreement P S bW b ζ hζ hζiso hindep φ ε s T noise X
      cases noise <;> exact he)
  have hiG : Integrable (fun z => G z * Q z) (μ.prod P) :=
    hiH.congr (hGeq.mono fun z hz => congrArg (fun t => t * Q z) hz.symm)
  refine ⟨M, hM0, hc, Z, A, Q, D, mZ, mA, mQ, mD, hZ, bA, hApoly, hAf, ?_, hiG, hiD, ?_⟩
  · filter_upwards [hVersion] with z hz
    refine ⟨hz.1, ?_, ?_⟩
    · rw [hz.2.2, hz.2.1]
      ring
    · change (_ * L z) = _
      rw [hz.2.1]
  · have hpaths := Measure.ae_ae_of_ae_prod hVersion
    filter_upwards [referencePathLaw_start_ae ν T x₁, hpaths] with X₁ hx₁ hvpath
    refine ⟨?_, ?_⟩
    · -- Zero directions have vanishing means and derivative.
      intro hzero
      have hc₀ (X₂) : c X₁ X₂ = 0 := by
        change inner ℝ (polymerLogKernel φ ε s T X₂) (g X₁) = 0
        rw [hzero, inner_zero_right]
      have ha₀ (x) : ∀ᵐ ω ∂P, A (X₁, x, ω) = 0 := by
        filter_upwards [hApoly X₁ x, hZ x] with ω ha hz
        rw [(ha hz.1).2]
        simp only [hc₀, integral_zero]
      have mz₀ : Measurable (fun _ : ℝ × Ω => (0 : ℝ)) := measurable_const
      have hI₀ := integral_versions_ae volume P
        (fun z : ℝ × Ω => deriv f.1 z.1 * A (X₁, z.1, z.2)) (fun _ => (0 : ℝ))
        (((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst).mul (mAj X₁)) mz₀
        (fun x => (ha₀ x).mono fun ω hω => by change deriv f.1 x * A (X₁, x, ω) = 0; rw [hω, mul_zero])
        (Filter.Eventually.of_forall fun _ => integrable_zero _ _ _)
      filter_upwards [ha₀ x₁, hI₀] with ω ha hi
      change (deriv F (slopePairing f (Z ω)) * (-I (X₁, ω)) +
        F (slopePairing f (Z ω)) * (c X₁ X₁ - A (X₁, x₁, ω))) * L (X₁, ω) = 0
      have hi' : I (X₁, ω) = 0 := by simpa only [I, integral_zero] using hi.2.2
      rw [hi', ha, hc₀, neg_zero, mul_zero, sub_self, mul_zero, zero_add, zero_mul]
    · -- Build scalar sections for the same partition and insertion versions.
      intro hn
      let g₁ : {v : PolymerGaussianSpace // v ≠ 0} := ⟨g X₁, hn⟩
      obtain ⟨_, _, _, Q', Y', q, _, _, mq, _, _, _, hqC, _, hQrep, hGQ, hDint, hver, _⟩ :=
        polymer_directional_sections_of_versions P S bW b ζ hζ hζiso hindep φ ε hε s T hT ν
          g₁ M (fun X₂ => hc X₁ X₂) f F hF x₁ X₁ hx₁ Z mZ
          (fun x => (hZ x).mono fun _ h => h.2) (fun x => (hZ x).mono fun _ h => h.1)
          (fun x ω => A (X₁, x, ω)) (mAj X₁) (bA X₁) (ha X₁) (hAf X₁)
      have hQQ : Q' =ᵐ[P] fun ω => Q (X₁, ω) := by
        filter_upwards [hver, hvpath] with ω h₁ h₂
        rw [h₁.2.1, h₂.2.2, h₂.2.1]
        ring
      have hDD : GaussianAnalysis.gaussianDirectionalDerivative V g₁ U q =ᵐ[P] fun ω => D (X₁, ω) := by
        filter_upwards [hver, hvpath] with ω h₁ h₂
        rw [h₁.2.2]
        change (_ * (pathWeight S bW φ ε s T X₁ ω /
          (mollifiedPartition S bW φ ε s T ν x₁ ω).toReal)) = (_ * L (X₁, ω))
        rw [h₂.2.1]
      refine ⟨q, mq, hqC, hQQ.symm.trans hQrep, hDD, ?_, hDint⟩
      apply hGQ.congr
      exact hQQ.mono fun ω hω => congrArg (fun t => V (g X₁) ω * t) hω

end KPZInvariance
