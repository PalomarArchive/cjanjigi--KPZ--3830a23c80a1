module

public import KPZInvariance.IBP.Forcing
public import KPZInvariance.IBP.InitialSlope

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

/-- The logarithmic slope pairing splits into the forcing and initial-slope
insertions, with absolute environment integrability; [BI-3.1a], [BI-3.4]. -/
theorem slopePairing_insertion_decomposition {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (Z : Ω → PositiveProfile) (hZ : IsMollifiedPartitionC1Version S b φ ε s T ν Z)
    (A U : ℝ × Ω → ℝ)
    (hA : IsForcingInsertionVersion S b φ ε s T ν A)
    (hU : IsInitialSlopeInsertionVersion S b φ ε s T ν U)
    (f : SpatialTestFunction) :
    Integrable (fun ω => slopePairing f (Z ω)) P ∧
    (fun ω => slopePairing f (Z ω)) =ᵐ[P]
      (fun ω => (∫ x, f.1 x * A (x, ω)) + ∫ x, f.1 x * U (x, ω)) := by
  -- Use the regularity version to identify the actual spatial derivative.
  obtain ⟨Z₀, mZ₀, _, hz₀⟩ := exists_mollifiedPartition_c1_provider P S b φ ε hε s T hT ν
  have hZZ : Z₀ =ᵐ[P] Z := positive_profile_versions_ae_eq P Z₀ Z mZ₀ hZ.1 (fun x => by
    filter_upwards [hz₀ x, hZ.2.2 x] with ω h₀ h
    exact (h₀.2 h₀.1).2.1.trans h.2.symm)
  let q : ℝ × Ω → ℝ := fun z => Real.log ((Z z.2).1 z.1)
  have mq : Measurable q := (continuous_eval.measurable.comp
    (((measurable_subtype_coe.comp hZ.1).comp measurable_snd).prodMk measurable_fst)).log
  let D := GaussianAnalysis.scalarSectionDerivative q
  have mD : Measurable D := GaussianAnalysis.measurable_scalarSectionDerivative_provider q mq
  have hd (x : ℝ) : (fun ω => D (x, ω)) =ᵐ[P] fun ω => A (x, ω) + U (x, ω) := by
    filter_upwards [hz₀ x, hZZ, hA.2 x, hU.2 x] with ω h₀ hzz ha hu
    obtain ⟨hdom, hspec⟩ := h₀
    obtain ⟨hiu, heu⟩ := hu.2 hdom
    have hea := ha.2 hdom
    have hder := (hspec hdom).2.2.2.2
    have hfun : (fun y => Real.log ((Z₀ ω).1 y)) = (fun y => Real.log ((Z ω).1 y)) :=
      congrArg (fun z : PositiveProfile => fun y => Real.log (z.1 y)) hzz
    rw [hfun] at hder
    have he := GaussianAnalysis.scalarSectionDerivative_eq_of_hasDerivAt_provider q x ω _ hder
    change D (x, ω) = _ at he
    rw [he, integral_add hea.1 hiu, ← hea.2]
    exact congrArg (A (x, ω) + ·) heu.symm
  -- Joint measurability permits a common event for almost every spatial point.
  have hall := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := P)
    (measurableSet_eq_fun mD (hA.1.add hU.1))).mp (Filter.Eventually.of_forall hd)
  have hiA := forcing_insertion_spatial_integrable P S b φ ε hε s T hT ν f A hA
  have hiU := initialSlope_version_spatial_integrable P S b φ ε hε s T hT ν U hU f
  have hpair : (fun ω => slopePairing f (Z ω)) =ᵐ[P]
      (fun ω => (∫ x, f.1 x * A (x, ω)) + ∫ x, f.1 x * U (x, ω)) := by
    filter_upwards [hall, hiA.prod_left_ae, hiU.prod_left_ae] with ω hdω hia hiu
    rw [(slopePairing_spatial_ibp_provider f (Z ω) (hZ.2.1 ω)).2.2]
    calc
      _ = ∫ x, f.1 x * (A (x, ω) + U (x, ω)) := by
        apply integral_congr_ae
        filter_upwards [hdω] with x hx
        have hlog := ((hZ.2.1 ω).log (fun y => (Z ω).2 y |>.ne')).differentiable (by norm_num)
        have he := GaussianAnalysis.scalarSectionDerivative_eq_of_hasDerivAt_provider q x ω _
          (hlog x).hasDerivAt
        exact congrArg (f.1 x * ·) (he.symm.trans hx)
      _ = _ := by simp_rw [mul_add]; exact integral_add hia hiu
  exact ⟨(hiA.integral_prod_right.add hiU.integral_prod_right).congr hpair.symm, hpair⟩

/-- Integrate the matched insertion difference against the spatial tests and
an environment derivative; this is the linear assembly in [BI-3.4]. -/
theorem matched_insertion_integral_algebra {X Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] (μ : Measure X) (P : Measure Ω)
    (w r : X → ℝ) (H : Ω → ℝ) (B C E : X × Ω → ℝ)
    (hH : Integrable H P) (hwr : Integrable (fun x => w x * r x) μ)
    (hB : ∀ x, Integrable (fun ω => H ω * B (x, ω)) P)
    (hC : ∀ x, Integrable (fun ω => H ω * C (x, ω)) P)
    (hE : ∀ x, Integrable (fun ω => H ω * E (x, ω)) P)
    (hiB : Integrable (fun x => w x * ∫ ω, H ω * B (x, ω) ∂P) μ)
    (hiC : Integrable (fun x => w x * ∫ ω, H ω * C (x, ω) ∂P) μ)
    (hiE : Integrable (fun x => w x * ∫ ω, H ω * E (x, ω) ∂P) μ)
    (he : ∀ x, ∀ᵐ ω ∂P, B (x, ω) - C (x, ω) = -r x - E (x, ω)) :
    (∫ x, w x * (∫ ω, H ω * B (x, ω) ∂P) ∂μ) -
      (∫ x, w x * (∫ ω, H ω * C (x, ω) ∂P) ∂μ) =
      -(∫ x, w x * r x ∂μ) * (∫ ω, H ω ∂P) -
        ∫ x, w x * (∫ ω, H ω * E (x, ω) ∂P) ∂μ := by
  have hx (x) : (∫ ω, H ω * B (x, ω) ∂P) - (∫ ω, H ω * C (x, ω) ∂P) =
      -r x * (∫ ω, H ω ∂P) - ∫ ω, H ω * E (x, ω) ∂P := by
    rw [← integral_sub (hB x) (hC x)]
    calc
      _ = ∫ ω, (-r x) * H ω - H ω * E (x, ω) ∂P := by
        apply integral_congr_ae
        filter_upwards [he x] with ω hω
        calc
          H ω * B (x, ω) - H ω * C (x, ω) = H ω * (B (x, ω) - C (x, ω)) := by ring
          _ = _ := by rw [hω]; ring
      _ = _ := by rw [integral_sub (hH.const_mul _) (hE x), integral_const_mul]
  rw [← integral_sub hiB hiC]
  have hpoint (x) : w x * (∫ ω, H ω * B (x, ω) ∂P) -
      w x * (∫ ω, H ω * C (x, ω) ∂P) =
      -(w x * r x) * (∫ ω, H ω ∂P) - w x * (∫ ω, H ω * E (x, ω) ∂P) := by
    rw [← mul_sub, hx]
    ring
  simp_rw [hpoint]
  have hir : Integrable (fun x => -(w x * r x) * (∫ ω, H ω ∂P)) μ := hwr.neg.mul_const _
  rw [integral_sub hir hiE, integral_mul_const, integral_neg]

/-- Bounded measurable J versions give all error-term integrability in [BI-3.4]. -/
theorem pathFunctionalJ_error_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → PositiveProfile) (mZ : Measurable Z)
    (E : (ℝ × ℝ) × Ω → ℝ) (mE : Measurable E)
    (C : ℝ) (bE : ∀ x ω, |E (x, ω)| ≤ C)
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F) :
    Integrable (fun ω => deriv F (slopePairing f (Z ω))) P ∧
    (∀ x : ℝ × ℝ, Integrable (fun ω =>
      deriv F (slopePairing f (Z ω)) * E (x, ω)) P) ∧
    Integrable (fun q : (ℝ × ℝ) × Ω => f.1 q.1.1 * deriv f.1 q.1.2 *
      (deriv F (slopePairing f (Z q.2)) * E q))
      (((volume : Measure ℝ).prod volume).prod P) ∧
    Integrable (fun x : ℝ × ℝ => f.1 x.1 * deriv f.1 x.2 *
      (∫ ω, deriv F (slopePairing f (Z ω)) * E (x, ω) ∂P))
      ((volume : Measure ℝ).prod volume) := by
  have my := measurable_slopePairing_version f Z mZ
  have md := (hF.1.continuous_deriv le_rfl).measurable.comp my
  obtain ⟨N, hN⟩ := hF.2
  have hN0 : 0 ≤ N := (norm_nonneg (F 0)).trans (hN 0).1
  have hd : Integrable (fun ω => deriv F (slopePairing f (Z ω))) P :=
    Integrable.of_bound md.aestronglyMeasurable N
      (Filter.Eventually.of_forall fun ω => (hN _).2)
  have hb (x ω) : ‖deriv F (slopePairing f (Z ω)) * E (x, ω)‖ ≤ N * C := by
    rw [norm_mul, Real.norm_eq_abs (E _)]
    exact mul_le_mul (hN _).2 (bE x ω) (abs_nonneg _) hN0
  have hi (x : ℝ × ℝ) : Integrable
      (fun ω => deriv F (slopePairing f (Z ω)) * E (x, ω)) P :=
    Integrable.of_bound (md.mul (mE.comp measurable_prodMk_left)).aestronglyMeasurable
      (N * C) (Filter.Eventually.of_forall (hb x))
  have hff : Integrable (fun x : ℝ × ℝ => f.1 x.1 * deriv f.1 x.2)
      ((volume : Measure ℝ).prod volume) :=
    (f.2.1.continuous.integrable_of_hasCompactSupport f.2.2).mul_prod
      ((f.2.1.continuous_deriv (by simp)).integrable_of_hasCompactSupport f.2.2.deriv)
  have mj : Measurable (fun q : (ℝ × ℝ) × Ω => f.1 q.1.1 * deriv f.1 q.1.2 *
      (deriv F (slopePairing f (Z q.2)) * E q)) :=
    ((f.2.1.continuous.measurable.comp measurable_fst.fst).mul
      ((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst.snd)).mul
      ((md.comp measurable_snd).mul mE)
  have hj : Integrable (fun q : (ℝ × ℝ) × Ω => f.1 q.1.1 * deriv f.1 q.1.2 *
      (deriv F (slopePairing f (Z q.2)) * E q))
      (((volume : Measure ℝ).prod volume).prod P) := by
    apply (hff.abs.mul_prod (integrable_const (N * C) : Integrable (fun _ : Ω => N * C) P)).mono'
      mj.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun q => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb q.1 q.2) (abs_nonneg _)
  refine ⟨hd, hi, hj, ?_⟩
  simpa only [integral_const_mul] using hj.integral_prod_left


end KPZInvariance
