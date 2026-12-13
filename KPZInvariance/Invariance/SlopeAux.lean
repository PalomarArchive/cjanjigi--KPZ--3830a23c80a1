module

public import KPZInvariance.IBP.ApproximateStein
public import KPZInvariance.Limits.LogPairing
public import KPZInvariance.Cancellation.FirstMeeting
public import GaussianAnalysis.Isonormal.HilbertBasis
public import PathLaws.Brownian.Existence.OneSided
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Limit and linearity details for the slope argument in [BI-6.2]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

/-- An integrable weight permits bounded continuous tests to pass through
L¹ convergence, by subsequence extraction and dominated convergence;
the bounded-convergence step in [BI-6.2]. -/
theorem integral_weight_mul_comp_tendsto_of_L1
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {l : Filter ι} [l.IsCountablyGenerated]
    (X : ι → Ω → ℝ) (Y H : Ω → ℝ)
    (hX : ∀ i, Integrable (X i) P) (hY : Integrable Y P) (hH : Integrable H P)
    (hL1 : Tendsto (fun i => ∫ ω, |X i ω - Y ω| ∂P) l (𝓝 0))
    (F : ℝ → ℝ) (hF : Continuous F) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    Tendsto (fun i => ∫ ω, H ω * F (X i ω) ∂P) l
      (𝓝 (∫ ω, H ω * F (Y ω) ∂P)) := by
  -- L¹ convergence gives convergence in measure and an a.e. subsubsequence.
  have hm : TendstoInMeasure P X l Y := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (by norm_num)
    have he (i) : eLpNorm (X i - Y) 1 P =
        ENNReal.ofReal (∫ ω, |X i ω - Y ω| ∂P) := by
      rw [eLpNorm_one_eq_lintegral_enorm (hX i |>.sub hY).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm ((hX i).sub hY)]
      rfl
    simp only [he]
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hL1
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _, hms⟩ := (hm.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  -- The fixed integrable weight supplies a common dominating function.
  apply tendsto_integral_of_dominated_convergence (fun ω => ‖H ω‖ * C)
  · intro n
    exact hH.aestronglyMeasurable.mul (hF.comp_aestronglyMeasurable (hX _).aestronglyMeasurable)
  · exact hH.norm.mul_const C
  · intro n
    exact ae_of_all _ fun ω => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · exact hms.mono fun ω hω => tendsto_const_nhds.mul ((hF.tendsto _).comp hω)

/-- Finite real linear combinations remain smooth and compactly supported;
the test-space closure used in [BI-6.2]. -/
theorem spatialTestFunction_fin_sum {n : ℕ} (a : Fin n → ℝ)
    (f : Fin n → SpatialTestFunction) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∑ i, a i * (f i).1 x) ∧
      HasCompactSupport (fun x => ∑ i, a i * (f i).1 x) := by
  refine ⟨ContDiff.sum (fun i _ => contDiff_const.mul (f i).2.1),
    ?_⟩
  classical
  have hs (s : Finset (Fin n)) : HasCompactSupport (fun x => ∑ i ∈ s, a i * (f i).1 x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      apply HasCompactSupport.of_support_subset_isCompact isCompact_empty
      intro x hx
      exact (hx rfl).elim
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((f i).2.2.mul_left (f := fun _ => a i)).add ih
  exact hs Finset.univ

/-- The literal distributional slope pairing is linear in finite spatial
test combinations; [BI-6.2]. Every summand has an absolute integral. -/
theorem slopePairing_fin_sum {n : ℕ} (a : Fin n → ℝ)
    (f : Fin n → SpatialTestFunction) (U : PositiveProfile) :
    slopePairing ⟨fun x => ∑ i, a i * (f i).1 x,
      spatialTestFunction_fin_sum a f⟩ U = ∑ i, a i * slopePairing (f i) U := by
  have hd (x : ℝ) : deriv (fun y => ∑ i, a i * (f i).1 y) x =
      ∑ i, a i * deriv (f i).1 x := by
    have he : (∑ i, fun y => a i * (f i).1 y) =
        (fun y => ∑ i, a i * (f i).1 y) := by
      ext y
      simp only [Finset.sum_apply]
    rw [← he]
    exact (HasDerivAt.sum (u := Finset.univ) (fun i _ =>
      ((f i).2.1.differentiable (by simp) x).hasDerivAt.const_mul (a i))).deriv
  simp only [slopePairing, hd, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (slopePairing_integrable_provider (f i) U).const_mul (a i))]
  simp only [integral_const_mul, Finset.sum_neg_distrib, mul_neg]

/-- A measurable physical J version has the same absolute expectation on
the original environment and K8's full-measure domain; [BI-4.8], [BI-6.2]. -/
theorem pathFunctionalJ_version_abs_expectation_eq
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (E : (ℝ × ℝ) × Ω → ℝ)
    (hE : IsPathFunctionalJExpectationVersion S b φ ε s T ν E) (x : Fin 2 → ℝ) :
    (∫ ω, |E ((x 0, x 1), ω)| ∂P) =
      ∫ ω : firstMeetingDomain S b φ ε s T ν x,
        |∫ p, pathFunctionalJ φ ε (pathDifference p.1 p.2)
          ⟨0, T.2⟩ ⟨⟨T, le_rfl⟩, T.2⟩
          ∂polymerPairLaw S b φ ε s T ν x ⟨ω.1, ω.2.1⟩|
        ∂P.comap Subtype.val := by
  have hd := firstMeetingDomain_ae_provider P S b φ ε hε s T hT ν x
  -- Pull the physical-version equality back to the full-measure subtype.
  rw [← hd.2.2.2.integral_comp (MeasurableEmbedding.subtype_coe hd.1)]
  apply integral_congr_ae
  filter_upwards [hd.2.2.2.quasiMeasurePreserving.ae (hE.2 (x 0) (x 1))] with ω hω
  exact congrArg abs (hω.2.2 (ω.2.1 0) (ω.2.1 1)).2

end KPZInvariance
