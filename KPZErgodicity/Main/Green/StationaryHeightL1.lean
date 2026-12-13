module

public import KPZErgodicity.Main.Green.StationaryMeanMoments
public import KPZErgodicity.Main.Green.StationaryMovingEndpoint
public import KPZErgodicity.Main.Green.StationarySpatialAverage
public import KPZErgodicity.Main.Green.StationaryL1Ergodic
public import KPZErgodicity.Main.Green.StationaryJointRestart
public import KPZErgodicity.Main.Green.StationarySpatialShift
public import KPZErgodicity.Main.Green.StationaryProductErgodic
public import HermiteSobolev.Symmetry.ShiftGroupLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open scoped ENNReal

namespace KPZErgodicity


private theorem dual_unit_shift_iterate
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (n : ℕ) (φ : HermiteSobolev.HDual) :
    (HermiteSobolev.dualSymmetry R (.shift 0 1))^[n] φ =
      HermiteSobolev.dualSymmetry R (.shift 0 (n : ℝ)) φ := by
  -- The strict dual translation laws identify each iterate with its parameter sum.
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have happly (q : HermiteSobolev.Symmetry) (ψ : HermiteSobolev.HDual) :
      G q ψ = HermiteSobolev.dualSymmetry R q ψ := by
    exact congrFun (congrArg (fun f : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (f : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG q)) ψ
  have hlaw := HermiteSobolev.dual_shift_zero_add ι U R G hG
  induction n with
  | zero =>
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, ← happly] using (hlaw.1 φ).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← happly, ← happly]
    simpa only [zero_add, Nat.cast_succ, add_comm, happly] using (hlaw.2 0 1 0 (n : ℝ) φ).symm

/-- The stationary Brownian-start heights and their spatial differences are integrable,
with the uniform bound of `stationary_brownian_start_spatial_abs_bound`. -/
theorem stationary_height_integrable_and_spatial_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample Ω → BrownianStartSolution) (hVm : Measurable V)
    (hV : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p)) :
    (∀ n j : ℕ, Integrable (fun p => Real.log
      (brownianStartValue 0 (V p) (n : ℝ) (by positivity) (j : ℝ))) (P.prod BM)) ∧
    (∀ n j : ℕ, Integrable (fun p => |Real.log
      (brownianStartValue 0 (V p) (n : ℝ) (by positivity) (j : ℝ)) - Real.log
      (brownianStartValue 0 (V p) (n : ℝ) (by positivity) 0)|) (P.prod BM) ∧
      (∫ p, |Real.log (brownianStartValue 0 (V p) (n : ℝ) (by positivity) (j : ℝ)) -
        Real.log (brownianStartValue 0 (V p) (n : ℝ) (by positivity) 0)| ∂P.prod BM)
        ≤ Real.sqrt |(j : ℝ)|) := by
  constructor
  · -- Apply the accepted moment estimate to each integer time and site.
    intro n j
    exact (stationary_brownian_start_height_integrable P W hW Z hZ BM hBM V hVm hV
      ⟨(n : ℝ), Nat.cast_nonneg n⟩ (j : ℝ)).1
  · -- The pinned Brownian profile gives a bound independent of time, including zero.
    intro n j
    exact (stationary_brownian_start_spatial_abs_bound P W hW Z hZ BM hBM V hV
      ⟨(n : ℝ), Nat.cast_nonneg n⟩ (j : ℝ)).2



private theorem stationary_height_unit_shift_orbit_ae
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p)) :
    ∀ᵐ p ∂P.1.prod BM, ∀ j : ℕ,
      (Real.log (brownianStartValue 0
        (V ((fun q : HermiteSobolev.HDual × C(ℝ, ℝ) =>
          (HermiteSobolev.dualSymmetry R (.shift 0 1) q.1,
            PathLaws.reanchorPath 1 q.2))^[j] p)) 1 (by positivity) 0) -
       Real.log (brownianStartValue 0
        (V ((fun q : HermiteSobolev.HDual × C(ℝ, ℝ) =>
          (HermiteSobolev.dualSymmetry R (.shift 0 1) q.1,
            PathLaws.reanchorPath 1 q.2))^[j] p)) 0 (by positivity) 0)) =
      (Real.log (brownianStartValue 0 (V p) 1 (by positivity) (j : ℝ)) -
       Real.log (brownianStartValue 0 (V p) 0 (by positivity) (j : ℝ))) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let T : HermiteSobolev.HDual × C(ℝ, ℝ) → HermiteSobolev.HDual × C(ℝ, ℝ) :=
    fun q => (HermiteSobolev.dualSymmetry R (.shift 0 1) q.1, PathLaws.reanchorPath 1 q.2)
  have hit (j : ℕ) (p : HermiteSobolev.HDual × C(ℝ, ℝ)) :
      T^[j] p = ((HermiteSobolev.dualSymmetry R (.shift 0 1))^[j] p.1,
        (PathLaws.reanchorPath 1)^[j] p.2) := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply', ih, T]
  -- Brownian paths are pinned, so their unit reanchor iterates agree with shifts.
  have hB := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun B => B)).2 hBM
  have hb (j : ℕ) : ∀ᵐ p ∂P.1.prod BM,
      (PathLaws.reanchorPath 1)^[j] p.2 = PathLaws.reanchorPath (j : ℝ) p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := P.1) (ν := BM)).ae (brownian_reanchor_iterate_ae BM hB j)
  -- The completed covariance event transfers back exactly to the product law.
  have hc := stationary_spatial_shift_integer_orbit_completion_ae ι U R P W hW hrecall Z hZ BM hBM V hV
  rw [Measure.ae_completion] at hc
  filter_upwards [hc, ae_all_iff.mpr hb] with p hp hpath
  intro j
  have h := hp (j : ℤ)
  simpa only [T, hit, dual_unit_shift_iterate, hpath, Int.cast_natCast] using h

/-- Finite spatial averages of unit increments have the same error law at every
integer time, by `stationary_brownian_start_integer_joint_increment_law`. -/
theorem stationary_height_spatial_average_error_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample Ω → BrownianStartSolution) (hVm : Measurable V)
    (hV : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p))
    (k m : ℕ) (a : ℝ) :
    Integrable (fun p => |(∑ j ∈ Finset.range m,
      (Real.log (brownianStartValue 0 (V p) ((k : ℝ) + 1) (by positivity) (j : ℝ)) -
       Real.log (brownianStartValue 0 (V p) (k : ℝ) (by positivity) (j : ℝ)))) /
       (m : ℝ) - a|) (P.prod BM) ∧
    Integrable (fun p => |(∑ j ∈ Finset.range m,
      (Real.log (brownianStartValue 0 (V p) 1 (by positivity) (j : ℝ)) -
       Real.log (brownianStartValue 0 (V p) 0 (by positivity) (j : ℝ)))) /
       (m : ℝ) - a|) (P.prod BM) ∧
    (∫ p, |(∑ j ∈ Finset.range m,
      (Real.log (brownianStartValue 0 (V p) ((k : ℝ) + 1) (by positivity) (j : ℝ)) -
       Real.log (brownianStartValue 0 (V p) (k : ℝ) (by positivity) (j : ℝ)))) /
       (m : ℝ) - a| ∂P.prod BM) =
    (∫ p, |(∑ j ∈ Finset.range m,
      (Real.log (brownianStartValue 0 (V p) 1 (by positivity) (j : ℝ)) -
       Real.log (brownianStartValue 0 (V p) 0 (by positivity) (j : ℝ)))) /
       (m : ℝ) - a| ∂P.prod BM) := by
  -- Height integrability gives integrable finite sums at both times.
  let H : ℕ → ℕ → BrownianStartSample Ω → ℝ := fun n j p =>
    Real.log (brownianStartValue 0 (V p) (n : ℝ) (by positivity) (j : ℝ))
  have hH : ∀ n j, Integrable (H n j) (P.prod BM) :=
    (stationary_height_integrable_and_spatial_bound P W hW Z hZ BM hBM V hVm hV).1
  have hi := spatial_average_errors_integrable (P.prod BM) H hH a 0 m k
  have hi0 := spatial_average_errors_integrable (P.prod BM) H hH a 0 m 0
  refine ⟨?_, ?_, ?_⟩
  · simpa only [H, Nat.cast_add, Nat.cast_one] using hi.1
  · simpa only [H, Nat.cast_zero, Nat.cast_one, zero_add] using hi0.1
  -- Apply the common law to the entire finite vector, then evaluate its error.
  have hv := stationary_brownian_start_integer_joint_increment_law P W hW Z hZ BM hBM V hV
    k m (fun i => (i.val : ℤ))
  have hf : Measurable (fun v : Fin m → ℝ =>
      |(∑ i, v i) / (m : ℝ) - a|) := by
    exact (((Finset.measurable_sum _ fun i _ => measurable_pi_apply i).div_const _).sub_const _).abs
  have he := (hv.comp hf).integral_eq
  simpa only [Function.comp_apply, ← Fin.sum_univ_eq_sum_range, Int.cast_natCast] using he


/-- Centered stationary Brownian-start height has sublinear L¹ time growth.
This combines `stationary_height_spatial_average_error_law`,
`stationary_product_ergodic`, and `spatial_average_time_growth_L1`, following
`runs/KM-PROVE-BROWNIAN-EXIT/spatial-approach.md`. -/
theorem stationary_brownian_start_centered_height_L1
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution) (hVm : Measurable V)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p)) :
    let H : ℕ → ℕ → BrownianStartSample HermiteSobolev.HDual → ℝ := fun n j p =>
      Real.log (brownianStartValue 0 (V p) (n : ℝ) (by positivity) (j : ℝ))
    let a := ∫ p, H 1 0 p - H 0 0 p ∂P.1.prod BM
    (∀ n j, Integrable (H n j) (P.1.prod BM)) ∧
    (∀ n, Integrable (fun p => |(H n 0 p - H 0 0 p) / (n : ℝ) - a|) (P.1.prod BM)) ∧
    Tendsto (fun n : ℕ => ∫ p, |(H n 0 p - H 0 0 p) / (n : ℝ) - a| ∂P.1.prod BM)
      atTop (𝓝 0) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let μ := P.1.prod BM
  let H : ℕ → ℕ → BrownianStartSample HermiteSobolev.HDual → ℝ := fun n j p =>
    Real.log (brownianStartValue 0 (V p) (n : ℝ) (by positivity) (j : ℝ))
  let f := fun p => H 1 0 p - H 0 0 p
  let a := ∫ p, f p ∂μ
  let T : HermiteSobolev.HDual × C(ℝ, ℝ) → HermiteSobolev.HDual × C(ℝ, ℝ) :=
    fun p => (HermiteSobolev.dualSymmetry R (.shift 0 1) p.1, PathLaws.reanchorPath 1 p.2)
  let e : ℕ → ℝ := fun m => ∫ p,
    |(∑ j ∈ Finset.range m, (H 1 j p - H 0 j p)) / (m : ℝ) - a| ∂μ
  have hH : ∀ n j, Integrable (H n j) μ :=
    (stationary_height_integrable_and_spatial_bound P.1 W hW Z hZ BM hBM V hVm hV).1
  have hf : Integrable f μ := (hH 1 0).sub (hH 0 0)
  -- The product ergodic theorem controls the actual orbit averages.
  have ht := stationary_product_ergodic ι U R P BM hBM
  have helim0 := tendsto_integral_abs_cesaro_sub_integral μ T ht.1 ht f hf
  have horbit := stationary_height_unit_shift_orbit_ae ι U R P W hW hrecall Z hZ BM hBM V hV
  have heq (m : ℕ) : e m = ∫ p, |(∑ j ∈ Finset.range m, f (T^[j] p)) /
      (m : ℝ) - (∫ p, f p ∂μ)| ∂μ := by
    apply integral_congr_ae
    filter_upwards [horbit] with p hp
    congr 2
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simpa only [f, H, T, Nat.cast_zero, Nat.cast_one] using (hp j).symm
  have helim : Tendsto e atTop (𝓝 0) := by
    apply helim0.congr'
    filter_upwards [] with m
    exact (heq m).symm
  -- Joint restart makes the entire finite-window error independent of time.
  have he (m : ℕ) (_ : 0 < m) (k : ℕ) :
      (∫ p, |(∑ j ∈ Finset.range m, (H (k + 1) j p - H k j p)) /
        (m : ℝ) - a| ∂μ) ≤ e m := by
    apply le_of_eq
    simpa only [e, H, Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
      (stationary_height_spatial_average_error_law P.1 W hW Z hZ BM hBM V hVm hV k m a).2.2
  -- Fix the spatial window before sending time to infinity; then enlarge it.
  have hC : ∀ n j, (∫ p, |H n j p - H n 0 p| ∂μ) ≤ Real.sqrt |(j : ℝ)| := by
    intro n j
    simpa only [H, Nat.cast_zero] using
      ((stationary_height_integrable_and_spatial_bound P.1 W hW Z hZ BM hBM V hVm hV).2 n j).2
  have hg := spatial_average_time_growth_L1 μ H hH (fun j => Real.sqrt |(j : ℝ)|) e a hC he helim
  refine ⟨hH, ?_, hg⟩
  intro n
  exact (spatial_average_errors_integrable μ H hH a n 0 0).2.1

end KPZErgodicity

end
