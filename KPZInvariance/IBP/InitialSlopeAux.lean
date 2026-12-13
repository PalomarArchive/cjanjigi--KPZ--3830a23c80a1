module

public import KPZInvariance.Frozen.BI.K6InitialSlope.InitialSlopeContraction
public import KPZInvariance.Frozen.BI.K6InitialSlope.InitialSlopeInsertionDomain
public import KPZInvariance.Frozen.BI.K6InitialSlope.InitialSlopeInsertion
public import KPZInvariance.Frozen.BI.K6InitialSlope.TerminalCovariancePrimitiveDomain
public import KPZInvariance.Frozen.BI.K6InitialSlope.TerminalCovariancePrimitiveExpectation
public import KPZInvariance.Frozen.BI.K6InitialSlope.IsMollifiedPartitionC1Version
public import KPZInvariance.Frozen.BI.K6InitialSlope.IsInitialSlopeInsertionVersion
public import KPZInvariance.Frozen.BI.K6InitialSlope.IsTerminalCovariancePrimitiveVersion
public import KPZInvariance.Mollified.Directional
public import KPZInvariance.Mollified.BoundedPairAverages

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace KPZInvariance

/-! ### Literal initial-data contraction, [BI-3.3] -/


/-! ### Guarded polymer expectations, [BI-3.3] -/





/-! ### Literal process-version predicates, [BI-3.3] -/









/-- Integrate the fixed-direction scalar Gaussian IBP over frozen reference
paths, treating zero directions separately; [BI-5.1] used in [BI-3.3]. -/
theorem integral_frozen_directional_sections {A Ω κ : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω] [Encodable κ]
    (ρ : Measure A) [SFinite ρ] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : PolymerGaussianSpace → Ω → ℝ) (hV : GaussianAnalysis.IsIsonormalProcess P V)
    (b : HilbertBasis κ ℝ PolymerGaussianSpace)
    (g : A → PolymerGaussianSpace)
    (Q D : A × Ω → ℝ)
    (hL : Integrable (fun z => GaussianAnalysis.basisSeriesRepresentative b V (g z.1) z.2 * Q z)
      (ρ.prod P)) (hD : Integrable D (ρ.prod P))
    (hsections : ∀ᵐ a ∂ρ,
      (g a = 0 → (fun ω => D (a, ω)) =ᵐ[P] 0) ∧
      ∀ h : g a ≠ 0,
        ∃ q : ℝ × ((PolymerGaussianSpace → ℝ) × Unit) → ℝ,
          Measurable q ∧ GaussianAnalysis.HasAEC1ScalarSections
            (P.map (GaussianAnalysis.gaussianResidualWithAux V ⟨g a, h⟩ (fun _ : Ω => ()))) q ∧
          ((fun ω => Q (a, ω)) =ᵐ[P] fun ω => q
            (V (GaussianAnalysis.unitDirection ⟨g a, h⟩) ω,
              GaussianAnalysis.gaussianResidualWithAux V ⟨g a, h⟩ (fun _ : Ω => ()) ω)) ∧
          (GaussianAnalysis.gaussianDirectionalDerivative V ⟨g a, h⟩ (fun _ : Ω => ()) q =ᵐ[P]
            fun ω => D (a, ω)) ∧
          Integrable (fun ω => V (g a) ω * Q (a, ω)) P ∧
          Integrable (GaussianAnalysis.gaussianDirectionalDerivative V ⟨g a, h⟩ (fun _ : Ω => ()) q) P) :
    (∫ z, GaussianAnalysis.basisSeriesRepresentative b V (g z.1) z.2 * Q z ∂ρ.prod P) =
      ∫ z, D z ∂ρ.prod P := by
  rw [integral_prod _ hL, integral_prod _ hD]
  apply integral_congr_ae
  filter_upwards [hsections] with a ha
  have hr := (GaussianAnalysis.basisSeriesRepresentative_spec_provider P b V hV (g a)).2.2
  have hmul : (fun ω => GaussianAnalysis.basisSeriesRepresentative b V (g a) ω * Q (a, ω)) =ᵐ[P]
      fun ω => V (g a) ω * Q (a, ω) := hr.mul (Filter.EventuallyEq.rfl)
  rw [integral_congr_ae hmul]
  by_cases hz : g a = 0
  · have hv₀ : V (g a) =ᵐ[P] 0 := by
      rw [hz]
      filter_upwards [hV.2.2.2.1 0 0 0 0] with ω hω
      change V 0 ω = 0
      simpa only [zero_smul, add_zero, zero_mul] using hω
    have hzero : (fun ω => V (g a) ω * Q (a, ω)) =ᵐ[P] fun _ => (0 : ℝ) := by
      filter_upwards [hv₀] with ω hω
      change V (g a) ω = 0 at hω
      rw [hω, zero_mul]
    rw [integral_congr_ae hzero]
    have hd₀ : (∫ ω, D (a, ω) ∂P) = 0 := by
      have hd := ha.1 hz
      exact (integral_congr_ae hd).trans (integral_zero _ _)
    rw [hd₀, integral_zero]
  · obtain ⟨q, mq, hqC, hq, hd, hi, hid⟩ := ha.2 hz
    have he := (hV.integral_directional_derivative_provider P V ⟨g a, hz⟩
      (fun _ : Ω => ()) measurable_const (indepFun_const_right _ ()) (fun ω => Q (a, ω)) q mq
      hqC hq hi hid).2.2
    exact he.trans (integral_congr_ae hd)

/-- Bounded terminal versions give all absolute integrals on the right of
 the finite-scale initial-data identity; [BI-3.3]. -/
theorem bounded_terminal_integrability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → PositiveProfile) (mZ : Measurable Z)
    (C : (ℝ × ℝ) × Ω → ℝ) (mC : Measurable C)
    (bC : ∀ x₁ x₂ ω, |C ((x₁, x₂), ω)| ≤ 1 / 2)
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F) :
    (∀ x₁ x₂, Integrable (fun ω => deriv F (slopePairing f (Z ω)) * C ((x₁, x₂), ω)) P) ∧
    Integrable (fun q : (ℝ × ℝ) × Ω => f.1 q.1.1 * deriv f.1 q.1.2 *
      (deriv F (slopePairing f (Z q.2)) * C q)) (((volume : Measure ℝ).prod volume).prod P) ∧
    Integrable (fun p : ℝ × ℝ => f.1 p.1 * deriv f.1 p.2 *
      (∫ ω, deriv F (slopePairing f (Z ω)) * C (p, ω) ∂P)) ((volume : Measure ℝ).prod volume) := by
  have my := measurable_slopePairing_version f Z mZ
  have md := hF.1.continuous_deriv le_rfl |>.measurable.comp my
  obtain ⟨B, hB⟩ := hF.2
  let G := fun q : (ℝ × ℝ) × Ω => deriv F (slopePairing f (Z q.2)) * C q
  have mg : Measurable G := (md.comp measurable_snd).mul mC
  have bg (q : (ℝ × ℝ) × Ω) : ‖G q‖ ≤ B * (1 / 2) := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using (hB _).2) (bC q.1.1 q.1.2 q.2)
      (abs_nonneg _) ((norm_nonneg (deriv F 0)).trans (hB 0).2)
  have hi (p : ℝ × ℝ) : Integrable (fun ω => G (p, ω)) P :=
    Integrable.of_bound (mg.comp measurable_prodMk_left).aestronglyMeasurable (B * (1 / 2))
      (Filter.Eventually.of_forall fun ω => bg (p, ω))
  have hf : Integrable f.1 := f.2.1.continuous.integrable_of_hasCompactSupport f.2.2
  have hd : Integrable (deriv f.1) :=
    (f.2.1.continuous_deriv (by simp)).integrable_of_hasCompactSupport f.2.2.deriv
  have hbase := (hf.mul_prod hd).mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) P)
  have hb : Integrable (fun q : (ℝ × ℝ) × Ω => f.1 q.1.1 * deriv f.1 q.1.2)
      (((volume : Measure ℝ).prod volume).prod P) := by
    simpa only [mul_one] using hbase
  have htot := hb.mul_bdd mg.aestronglyMeasurable (Filter.Eventually.of_forall bg)
  refine ⟨fun x₁ x₂ => hi (x₁, x₂), htot, ?_⟩
  have ho := htot.integral_prod_left
  simpa only [integral_const_mul] using ho

/-- The initial-noise application of the one-direction Gaussian identity,
 integrated over the frozen first reference path; [BI-3.3], [BI-5.1].
 The contraction means retain the chain and normalization terms. -/
theorem exists_initial_directional_ibp {Ω ι κ : Type*}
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
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F) (x₁ : ℝ) :
    let g := polymerInsertionDirection φ ε s T .initialSlope
    let c := fun X₁ X₂ => polymerShiftCoefficient φ ε s T (g X₁) X₂
    ∃ (M : ℝ) (Z : Ω → PositiveProfile)
      (A : C(Icc (0 : ℝ) (T : ℝ), ℝ) × ℝ × Ω → ℝ),
      Measurable Z ∧ Measurable A ∧ (∀ X₁ x ω, |A (X₁, x, ω)| ≤ M) ∧
      (∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S bW φ ε s T ν x ∧
        (Z ω).1 x = (mollifiedPartition S bW φ ε s T ν x ω).toReal) ∧
      (∀ X₁ x, ∀ᵐ ω ∂P, ∀ hω : ω ∈ polymerDomain S bW φ ε s T ν x,
        Integrable (c X₁) (polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) ∧
        A (X₁, x, ω) = ∫ X₂, c X₁ X₂ ∂polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) ∧
      (∀ X₁ ω, Integrable (fun x => deriv f.1 x * A (X₁, x, ω))) ∧
      let L := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
        mollifiedSlope φ ε (S.B z.2) (z.1 ⟨T, T.2, le_rfl⟩) *
          (F (slopePairing f (Z z.2)) * pathWeight S bW φ ε s T z.1 z.2 /
            (mollifiedPartition S bW φ ε s T ν x₁ z.2).toReal)
      let R := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
        (deriv F (slopePairing f (Z z.2)) * (-(∫ x, deriv f.1 x * A (z.1, x, z.2))) +
          F (slopePairing f (Z z.2)) * (c z.1 z.1 - A (z.1, x₁, z.2))) *
            (pathWeight S bW φ ε s T z.1 z.2 /
              (mollifiedPartition S bW φ ε s T ν x₁ z.2).toReal)
      Integrable L ((referencePathLaw ν T x₁).prod P) ∧
      Integrable R ((referencePathLaw ν T x₁).prod P) ∧
      (∫ z, L z ∂(referencePathLaw ν T x₁).prod P) =
        ∫ z, R z ∂(referencePathLaw ν T x₁).prod P := by
  intro g c
  let V := polymerGaussianProcess S ζ
  let ρ := referencePathLaw ν T x₁
  have : IsProbabilityMeasure ρ := by unfold ρ referencePathLaw; infer_instance
  have hV := polymer_gaussian_process_isonormal_provider P S ζ hζiso hindep
  obtain ⟨M, _, _, Z, A, Q, D, mZ, mA, _, _, hz, ba, ha, hAf, hver, hiL, hiD, hsections⟩ :=
    polymer_directional_derivative_joint_integrable_provider P S bW b ζ hζ hζiso hindep
      φ ε hε s T hT ν .initialSlope f F hF x₁
  have he := integral_frozen_directional_sections ρ P V hV b g Q D hiL hiD hsections
  have hcoord (X) := polymer_insertion_process_agreement P S bW b ζ hζ hζiso hindep
    φ ε s T .initialSlope X
  have hcoord_prod : ∀ᵐ z ∂ρ.prod P,
      GaussianAnalysis.basisSeriesRepresentative b V (g z.1) z.2 =
        mollifiedSlope φ ε (S.B z.2) (z.1 ⟨T, T.2, le_rfl⟩) := by
    have hg := (polymer_insertion_direction_bounds_provider φ ε s T .initialSlope).1
    have mg := measurable_insertion_evaluation P V hV b g hg
    have mB : Measurable S.B :=
      aemeasurable_iff_measurable.mp S.brownian.aemeasurable_and_zero_provider.1
    have mU : Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
        mollifiedSlope φ ε (S.B z.2) (z.1 ⟨T, T.2, le_rfl⟩)) :=
      (mollifiedSlope_joint_measurable φ ε).comp
        ((mB.comp measurable_snd).prodMk ((ContinuousMap.measurable_eval _).comp measurable_fst))
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun mg mU)).mpr
      (Filter.Eventually.of_forall hcoord)
  refine ⟨M, Z, A, mZ, mA, ba, hz, ha, hAf, ?_⟩
  dsimp only
  have hleft : (fun z => GaussianAnalysis.basisSeriesRepresentative b V (g z.1) z.2 * Q z) =ᵐ[ρ.prod P]
      (fun z => mollifiedSlope φ ε (S.B z.2) (z.1 ⟨T, T.2, le_rfl⟩) *
        (F (slopePairing f (Z z.2)) * pathWeight S bW φ ε s T z.1 z.2 /
          (mollifiedPartition S bW φ ε s T ν x₁ z.2).toReal)) := by
    filter_upwards [hcoord_prod, hver] with z hc hv
    rw [hc, hv.2.1]
  have hright := hver.mono fun _ hv => hv.2.2
  exact ⟨hiL.congr hleft, hiD.congr hright,
    (integral_congr_ae hleft).symm.trans (he.trans (integral_congr_ae hright))⟩

/-- A jointly measurable signed initial insertion on its integrable polymer
 domain, constructed before spatial tests; [BI-3.3]. -/
theorem exists_initialSlope_insertion_version {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) :
    ∃ U : ℝ × Ω → ℝ, IsInitialSlopeInsertionVersion S b φ ε s T ν U := by
  -- K3 supplies insertion integrability at each fixed start.
  obtain ⟨Z, mZ, _, hZ⟩ := exists_mollifiedPartition_c1_provider P S b φ ε hε s T hT ν
  have hw := pathWeight_joint_provider P S b φ ε s T
  have mB : Measurable S.B :=
    aemeasurable_iff_measurable.mp S.brownian.aemeasurable_and_zero_provider.1
  let G := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
    mollifiedSlope φ ε (S.B q.2) (q.1 ⟨T, T.2, le_rfl⟩)
  have mG : Measurable G := (mollifiedSlope_joint_measurable φ ε).comp
    ((mB.comp measurable_snd).prodMk ((ContinuousMap.measurable_eval _).comp measurable_fst))
  -- Integrate the signed weighted insertion under the translated Wiener law.
  let U := fun q : ℝ × Ω => (∫ X, pathWeight S b φ ε s T X q.2 * G (X, q.2)
    ∂referencePathLaw ν T q.1) / (Z q.2).1 q.1
  have mU : Measurable U :=
    (integral_referencePathLaw_measurable T ν _ (hw.2.2.2.1.mul mG)).div
      (continuous_eval.measurable.comp
        (((measurable_subtype_coe.comp mZ).comp measurable_snd).prodMk measurable_fst))
  refine ⟨U, mU, fun x => ?_⟩
  filter_upwards [hZ x] with ω hz
  refine ⟨hz.1, fun hω => ?_⟩
  have hi := (hz.2 hω).2.2.2.1
  refine ⟨hi, ?_⟩
  have he := integral_withDensity_normalized (referencePathLaw ν T x)
    (fun X => pathWeight S b φ ε s T X ω) (fun X => G (X, ω))
    hw.2.2.2.1.of_uncurry_right (fun X => (hw.2.2.2.2 X ω).2.1.le)
    (mollifiedPartition S b φ ε s T ν x ω) hω.1 hω.2 hi
  change (_ / (Z ω).1 x) = _
  rw [(hz.2 hω).2.1]
  exact he.2.symm

/-- The terminal bounded two-replica insertion has a jointly measurable
version on every fixed pair of polymer domains; [BI-3.3]. -/
theorem exists_terminalCovariancePrimitive_version {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) :
    ∃ C : (ℝ × ℝ) × Ω → ℝ,
      IsTerminalCovariancePrimitiveVersion S b φ ε s T ν C ∧
      ∀ x₁ x₂ ω, |C ((x₁, x₂), ω)| ≤ 1 / 2 := by
  obtain ⟨Z, mZ, _, hz⟩ := exists_mollifiedPartition_c1_provider P S b φ ε hε s T hT ν
  let c := fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    φ.covariancePrimitive ε (p.2 ⟨T, T.2, le_rfl⟩ - p.1 ⟨T, T.2, le_rfl⟩)
  have hc : Continuous c := (φ.covariancePrimitive_properties_provider ε).2.1.continuous.comp
    ((continuous_eval_const _).comp continuous_snd |>.sub
      ((continuous_eval_const _).comp continuous_fst))
  have bc (X₁ X₂ : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : |c (X₁, X₂)| ≤ 1 / 2 :=
    (φ.covariancePrimitive_properties_provider ε).2.2.2.2.1 _
  obtain ⟨C, hC, bC, _⟩ := exists_bounded_polymer_pair_mean P S b φ ε s T ν Z mZ
    c hc (1 / 2) (by norm_num) bc
    (fun x => (hz x).mono fun ω hω => ⟨hω.1, (hω.2 hω.1).2.1⟩)
  refine ⟨C, ⟨hC.1, fun x₁ x₂ => ?_⟩, bC⟩
  filter_upwards [hC.2 x₁ x₂] with ω hω
  refine ⟨hω.1, hω.2.1, fun h₁ h₂ => ?_⟩
  obtain ⟨hi, he⟩ := hω.2.2 h₁ h₂
  exact ⟨hi, he⟩

/-- Absolute spatial and environment integration of a signed initial
insertion version follows from K3's absolute insertion moments; [BI-3.3]. -/
theorem initialSlope_version_spatial_integrable {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (U : ℝ × Ω → ℝ) (hU : IsInitialSlopeInsertionVersion S b φ ε s T ν U)
    (f : SpatialTestFunction) :
    Integrable (fun q : ℝ × Ω => f.1 q.1 * U q) ((volume : Measure ℝ).prod P) := by
  obtain ⟨A₁, A₂, _, mA₂, hpos, ha, hmom⟩ :=
    mollified_insertions_spatial_moments_provider P S b φ ε hε s T hT ν
  have hb (x) : ∀ᵐ ω ∂P, |U (x, ω)| ≤ A₂ x ω := by
    filter_upwards [ha x, hU.2 x] with ω ha hu
    obtain ⟨hi, he⟩ := hu.2 hu.1
    rw [he]
    change |∫ X, mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩)
      ∂polymerLaw S b φ ε s T ν x ⟨ω, hu.1⟩| ≤ A₂ x ω
    have heabs : (∫ X, |mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩)|
      ∂polymerLaw S b φ ε s T ν x ⟨ω, hu.1⟩) = A₂ x ω := by
      have ho := ofReal_integral_norm_eq_lintegral_enorm hi
      simp only [Real.norm_eq_abs, Real.enorm_eq_ofReal_abs] at ho
      have hh := (ha.2 hu.1).2
      change ENNReal.ofReal (A₂ x ω) = ∫⁻ X, ENNReal.ofReal
        |mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩)|
        ∂polymerLaw S b φ ε s T ν x ⟨ω, hu.1⟩ at hh
      rw [← hh] at ho
      have ht := congrArg ENNReal.toReal ho
      simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _),
        ENNReal.toReal_ofReal (hpos x ω).2] using ht
    have hn := norm_integral_le_integral_norm
      (fun X => mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩))
      (μ := polymerLaw S b φ ε s T ν x ⟨ω, hu.1⟩)
    simpa only [Real.norm_eq_abs, heabs] using hn
  let H := fun q : ℝ × Ω => |f.1 q.1| * A₂ q.1 q.2
  have mH : Measurable H := (f.2.1.continuous.measurable.comp measurable_fst).norm.mul mA₂
  have nH (q : ℝ × Ω) : 0 ≤ H q := mul_nonneg (abs_nonneg _) (hpos q.1 q.2).2
  have hp := hmom f 1 le_rfl
  have hiH : Integrable H ((volume : Measure ℝ).prod P) := by
    apply (integrable_prod_iff' mH.aestronglyMeasurable).mpr
    refine ⟨hp.1.mono (fun _ h => h.2), ?_⟩
    have hi := hp.2.2.integrable (by simp)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (nH _)] using hi
  have mG : Measurable (fun q : ℝ × Ω => f.1 q.1 * U q) :=
    (f.2.1.continuous.measurable.comp measurable_fst).mul hU.1
  apply hiH.mono' mG.aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le mG.norm mH)).mpr
  refine Filter.Eventually.of_forall fun x => (hb x).mono fun ω hω => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)



/-- Fubini and the two zero-mean terms reduce the averaged directional
 derivative to the terminal term, with all inner and outer integrals
 absolutely integrable; [BI-3.3]. -/
theorem initialSlope_chain_cancellation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : SpatialTestFunction)
    (hz : (∫ x, deriv f.1 x) = 0) (A : X × ℝ → ℝ) (mA : Measurable A) (M : ℝ) (bA : ∀ X x, |A (X, x)| ≤ M)
    (r : X → ℝ) (hr : Integrable r μ) (C : ℝ → ℝ) (mC : Measurable C)
    (bC : ∀ x, |C x| ≤ 1 / 2) (x₁ a d : ℝ)
    (hmean : ∀ᵐ x, (∫ X, A (X, x) ∂μ) = (∫ X, r X ∂μ) + C x)
    (hnorm : (∫ X, r X - A (X, x₁) ∂μ) = 0) :
    Integrable (deriv f.1) ∧ (∀ x, Integrable (fun X => A (X, x)) μ) ∧
    (∀ X, Integrable (fun x => deriv f.1 x * A (X, x))) ∧
    Integrable (fun X => r X - A (X, x₁)) μ ∧
    Integrable (fun X => a * (-(∫ x, deriv f.1 x * A (X, x))) + d * (r X - A (X, x₁))) μ ∧
    Integrable (fun x => deriv f.1 x * C x) ∧
    (∫ X, a * (-(∫ x, deriv f.1 x * A (X, x))) + d * (r X - A (X, x₁)) ∂μ) =
      -a * (∫ x, deriv f.1 x * C x) := by
  have hf : Integrable (deriv f.1) :=
    (f.2.1.continuous_deriv (by simp)).integrable_of_hasCompactSupport f.2.2.deriv
  have hbase := hf.mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : X => (1 : ℝ)) μ)
  have hi : Integrable (fun q : ℝ × X => deriv f.1 q.1 * A (q.2, q.1)) (volume.prod μ) := by
    have ms : Measurable (fun q : ℝ × X => A (q.2, q.1)) :=
      mA.comp (f := fun q : ℝ × X => (q.2, q.1)) measurable_swap
    have h := hbase.mul_bdd ms.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using bA q.2 q.1)
    simpa only [mul_one] using h
  have hiA (x : ℝ) : Integrable (fun X => A (X, x)) μ :=
    Integrable.of_bound (mA.comp measurable_prodMk_right).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun X => by simpa only [Real.norm_eq_abs] using bA X x)
  have hiC : Integrable (fun x => deriv f.1 x * C x) :=
    hf.mul_bdd mC.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using bC x)
  have hspace : (∫ X, (∫ x, deriv f.1 x * A (X, x)) ∂μ) = ∫ x, deriv f.1 x * C x := by
    rw [← integral_prod_symm _ hi, integral_prod _ hi]
    simp_rw [integral_const_mul]
    calc
      _ = ∫ x, deriv f.1 x * ((∫ X, r X ∂μ) + C x) :=
        integral_congr_ae (hmean.mono fun x hx => congrArg (deriv f.1 x * ·) hx)
      _ = _ := by
        simp_rw [mul_add]
        rw [integral_add (hf.mul_const _) hiC, integral_mul_const, hz, zero_mul, zero_add]
  have h1 : Integrable (fun X => a * (-(∫ x, deriv f.1 x * A (X, x)))) μ := hi.integral_prod_right.neg.const_mul a
  have h2 : Integrable (fun X => d * (r X - A (X, x₁))) μ := (hr.sub (hiA x₁)).const_mul d
  refine ⟨hf, hiA, fun X => hf.mul_bdd
    (mA.comp measurable_prodMk_left).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using bA X x),
    hr.sub (hiA x₁), h1.add h2, hiC, ?_⟩
  rw [integral_add h1 h2,
    integral_const_mul, integral_neg, hspace, integral_const_mul, hnorm, mul_zero, add_zero]
  ring


end KPZInvariance
