module

public import PathLaws.Polymer.OCY.TodaRowLiftDiffusion
public import PathLaws.Polymer.OCY.TodaRowLiftMaxTail

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

/-- Each original driver in `toda_row_lift_diffusion_generator` has the
one-time Gaussian law, including the final scalar driver. See
`runs/KM-PROVE-TODA-COMPACT-AFFINE/r3-fast/result.md`. -/
theorem toda_row_lift_affine_brownian_coordinate_law (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (t : ℝ≥0) (j : Fin (n + 2)) :
    HasLaw (fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) a.1 a.2 j t)
      (gaussianReal 0 t) ((brownianInputLaw n W).prod W.toMeasure) := by
  -- The lower row and final scalar retain their original marginal laws.
  have hp : MeasurePreserving (fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) a.1 a.2 j)
      ((brownianInputLaw n W).prod W.toMeasure) W.toMeasure := by
    cases j using Fin.lastCases with
    | last =>
      simpa only [Fin.snoc_last] using
        (measurePreserving_snd (μ := brownianInputLaw n W) (ν := W.toMeasure))
    | cast i =>
      simp only [Fin.snoc_castSucc]
      change MeasurePreserving ((fun v : InputPaths n => v i) ∘ Prod.fst) _ _
      exact (measurePreserving_eval (fun _ : Fin (n + 1) => W.toMeasure) i).comp
        (measurePreserving_fst (μ := brownianInputLaw n W) (ν := W.toMeasure))
  exact (hW.toIsPreBrownianReal.hasLaw_eval t).comp hp.hasLaw

/-- The common lower coordinates and independent final scalar have their joint
product Gaussian law in `toda_row_lift_diffusion_generator`; see
`runs/KM-PROVE-TODA-COMPACT-AFFINE/r3-fast/result.md`. -/
theorem toda_row_lift_affine_brownian_driver_law (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) (t : ℝ≥0) :
    ((brownianInputLaw n W).prod W.toMeasure).map
      (fun a : InputPaths n × C(ℝ≥0, ℝ) => ((fun i => a.1 i t), a.2 t)) =
      (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 t)).prod (gaussianReal 0 t) := by
  classical
  -- Product independence makes the lower evaluations and final scalar jointly Gaussian.
  have ht := hW.toIsPreBrownianReal.hasLaw_eval t
  have hlower : (brownianInputLaw n W).map (fun a i => a i t) =
      Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 t) := by
    change (Measure.pi (fun _ : Fin (n + 1) => W.toMeasure)).map _ = _
    rw [Measure.pi_map_pi (fun _ => ht.aemeasurable)]
    simp only [ht.map_eq]
  have hm : Measurable (fun a : InputPaths n => fun i => a i t) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  rw [← hlower, ← ht.map_eq, Measure.map_prod_map _ _ hm (ContinuousMap.measurable_eval t)]
  rfl

/-- The free affine driver in `toda_row_lift_diffusion_generator` scales with
square-root time, preserving common lower noise; see
`runs/KM-PROVE-TODA-COMPACT-AFFINE/r3-fast/result.md`. -/
theorem toda_row_lift_affine_brownian_scaling (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) (t : ℝ≥0) :
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let Z := fun (s : ℝ≥0) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      ((Fin.snoc (fun i => a.1 i s) (a.2 s) : TodaState (n + 1)),
        (fun i => a.1 i s : TodaState n))
    μ.map (Z t) = (μ.map (Z 1)).map (fun v => Real.sqrt (t : ℝ) • v) := by
  classical
  intro μ Z
  let A := fun p : (Fin (n + 1) → ℝ) × ℝ =>
    ((Fin.snoc p.1 p.2 : TodaState (n + 1)), p.1)
  let D := fun (s : ℝ≥0) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
    ((fun i => a.1 i s), a.2 s)
  let c : ℝ := Real.sqrt (t : ℝ)
  let S := fun p : (Fin (n + 1) → ℝ) × ℝ => ((fun i => c * p.1 i), c * p.2)
  have hA : Measurable A := by
    apply Measurable.prodMk _ measurable_fst
    apply Measurable.of_eval
    intro j
    cases j using Fin.lastCases with
    | last => simpa [A] using (measurable_snd : Measurable (Prod.snd : (Fin (n + 1) → ℝ) × ℝ → ℝ))
    | cast i => simpa only [A, Fin.snoc_castSucc, Function.comp_def] using ((measurable_pi_apply i).comp measurable_fst :
        Measurable (fun p : (Fin (n + 1) → ℝ) × ℝ => p.1 i))
  have hD (s : ℝ≥0) : Measurable (D s) := by
    change Measurable (fun a : InputPaths n × C(ℝ≥0, ℝ) => ((fun i => a.1 i s), a.2 s))
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro i
      exact (ContinuousMap.measurable_eval s).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact (ContinuousMap.measurable_eval s).comp measurable_snd
  have hS : Measurable S := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro i
      exact measurable_const.mul ((measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : (Fin (n + 1) → ℝ) × ℝ → (Fin (n + 1) → ℝ))))
    · exact measurable_const.mul measurable_snd
  have hscale := row_scalar_gaussian_scaling t
  -- Scaling each independent unit-time Gaussian gives variance `t`, also at zero.
  have hrow : (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)).map
      (fun v i => c * v i) = Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 t) := by
    rw [Measure.pi_map_pi (fun _ => hscale.aemeasurable)]
    simp only [hscale.map_eq]
  have hscalar : (gaussianReal 0 1).map (fun x : ℝ => c * x) = gaussianReal 0 t := hscale.map_eq
  have hjoint : ((Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)).prod
      (gaussianReal 0 1)).map S =
      (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 t)).prod (gaussianReal 0 t) := by
    rw [← hrow, ← hscalar]
    exact (Measure.map_prod_map (f := fun v : Fin (n + 1) → ℝ => fun i => c * v i)
      (g := fun x : ℝ => c * x) _ _
      (Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i))
      (measurable_const.mul measurable_id)).symm
  have hcomm : (fun v : TodaState (n + 1) × TodaState n => c • v) ∘ A = A ∘ S := by
    funext p
    apply Prod.ext
    · funext j
      cases j using Fin.lastCases with
      | last => simp [A, S, Fin.snoc_last, c, Pi.smul_apply, smul_eq_mul]
      | cast i => simp [A, S, Fin.snoc_castSucc, c, Pi.smul_apply, smul_eq_mul]
    · funext i
      rfl
  have hZ (s : ℝ≥0) : Z s = A ∘ D s := rfl
  rw [hZ t, hZ 1, ← Measure.map_map hA (hD t), ← Measure.map_map hA (hD 1),
    toda_row_lift_affine_brownian_driver_law n W hW t,
    toda_row_lift_affine_brownian_driver_law n W hW 1,
    Measure.map_map (show Measurable (fun v : TodaState (n + 1) × TodaState n => c • v) from (continuous_id.const_smul c).measurable) hA, hcomm,
    ← Measure.map_map hA hS, hjoint]

/-- The free affine driver in `toda_row_lift_diffusion_generator` is centered
against every continuous linear functional; see
`runs/KM-PROVE-TODA-COMPACT-AFFINE/r3-fast/result.md`. -/
theorem toda_row_lift_affine_brownian_centered (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (L : (TodaState (n + 1) × TodaState n) →L[ℝ] ℝ) :
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let Z := fun (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      ((Fin.snoc (fun i => a.1 i 1) (a.2 1) : TodaState (n + 1)),
        (fun i => a.1 i 1 : TodaState n))
    Integrable (fun a => L (Z a)) μ ∧ ∫ a, L (Z a) ∂μ = 0 := by
  classical
  intro μ Z
  let B := fun (j : Fin (n + 2)) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
    Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) a.1 a.2 j 1
  let X := fun j : Fin (n + 2) => ((Pi.single j 1 : TodaState (n + 1)), (0 : TodaState n))
  let Y := fun i : Fin (n + 1) => ((0 : TodaState (n + 1)), (Pi.single i 1 : TodaState n))
  have hB (j : Fin (n + 2)) : Integrable (B j) μ ∧ ∫ a, B j a ∂μ = 0 := by
    have h := toda_row_lift_affine_brownian_coordinate_law n W hW 1 j
    refine ⟨h.integrable ((memLp_id_gaussianReal 1).integrable (by simp)), ?_⟩
    simpa only [B, μ, Function.comp_apply, id_eq, integral_id_gaussianReal] using
      h.integral_comp (aestronglyMeasurable_id : AEStronglyMeasurable id (gaussianReal 0 1))
  -- Expand in the upper and lower coordinate bases, with common drivers repeated.
  have hreconstruct (a : InputPaths n × C(ℝ≥0, ℝ)) :
      Z a = (∑ j, (B j a) • X j) + ∑ i, (B i.castSucc a) • Y i := by
    apply Prod.ext
    · funext j
      cases j using Fin.lastCases with
      | last => simp [Z, B, X, Y, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      | cast i => simp [Z, B, X, Y, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · funext i
      simp [Z, B, X, Y, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hexp (a : InputPaths n × C(ℝ≥0, ℝ)) : L (Z a) =
      (∑ j, B j a * L (X j)) + ∑ i, B i.castSucc a * L (Y i) := by
    rw [hreconstruct, map_add, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
  have h₁ : Integrable (fun a => ∑ j, B j a * L (X j)) μ :=
    integrable_finsetSum _ fun j _ => (hB j).1.mul_const _
  have h₂ : Integrable (fun a => ∑ i, B i.castSucc a * L (Y i)) μ :=
    integrable_finsetSum _ fun i _ => (hB i.castSucc).1.mul_const _
  refine ⟨(h₁.add h₂).congr (Filter.Eventually.of_forall fun a => (hexp a).symm), ?_⟩
  simp_rw [hexp]
  rw [integral_add h₁ h₂, integral_finsetSum _ (fun j _ => (hB j).1.mul_const _),
    integral_finsetSum _ (fun i _ => (hB i.castSucc).1.mul_const _)]
  simp only [integral_mul_const, (hB _).2, zero_mul, Finset.sum_const_zero, add_zero]

/-- The original drivers of `toda_row_lift_diffusion_generator` have the
finite product Gaussian law, as used in
`runs/KM-PROVE-TODA-COMPACT-AFFINE/r3-fast/result.md`. -/
theorem toda_row_lift_affine_brownian_vector_law (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) (t : ℝ≥0) :
    ((brownianInputLaw n W).prod W.toMeasure).map
      (fun a : InputPaths n × C(ℝ≥0, ℝ) => fun j : Fin (n + 2) =>
        Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) a.1 a.2 j t) =
      Measure.pi (fun _ : Fin (n + 2) => gaussianReal 0 t) := by
  classical
  let D := fun (a : InputPaths n × C(ℝ≥0, ℝ)) => ((fun i => a.1 i t), a.2 t)
  let S := fun p : (Fin (n + 1) → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (n + 2) → ℝ)
  have hD : Measurable D := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro i
      exact (ContinuousMap.measurable_eval t).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact (ContinuousMap.measurable_eval t).comp measurable_snd
  have hS : Measurable S := by
    apply Measurable.of_eval
    intro j
    cases j using Fin.lastCases with
    | last => simpa [S] using (measurable_snd : Measurable (Prod.snd : (Fin (n + 1) → ℝ) × ℝ → ℝ))
    | cast i => simpa only [S, Fin.snoc_castSucc, Function.comp_def] using
        ((measurable_pi_apply i).comp measurable_fst :
          Measurable (fun p : (Fin (n + 1) → ℝ) × ℝ => p.1 i))
  have hp := ((measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 2) => gaussianReal 0 t) (Fin.last (n + 1))).symm).comp
      (Measure.measurePreserving_swap (μ := Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 t))
        (ν := gaussianReal 0 t))
  have hs : ((Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 t)).prod (gaussianReal 0 t)).map S =
      Measure.pi (fun _ : Fin (n + 2) => gaussianReal 0 t) := by
    simpa [S, Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_last'] using hp.map_eq
  have heq : (fun a : InputPaths n × C(ℝ≥0, ℝ) => fun j : Fin (n + 2) =>
      Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) a.1 a.2 j t) = S ∘ D := by
    funext a j
    cases j using Fin.lastCases with
    | last => simp [S, D]
    | cast i => simp [S, D]
  rw [heq, ← Measure.map_map hS hD,
    toda_row_lift_affine_brownian_driver_law n W hW t, hs]

/-- The independent driver covariance in `toda_row_lift_diffusion_generator`
is the identity matrix; see
`runs/KM-PROVE-TODA-COMPACT-AFFINE/r3-fast/result.md`. -/
theorem toda_row_lift_affine_brownian_driver_covariance (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) (j k : Fin (n + 2)) :
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let B := fun (i : Fin (n + 2)) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) a.1 a.2 i 1
    Integrable (fun a => B j a * B k a) μ ∧
      (∫ a, B j a * B k a ∂μ) = if j = k then 1 else 0 := by
  classical
  intro μ B
  have hB (i : Fin (n + 2)) := toda_row_lift_affine_brownian_coordinate_law n W hW 1 i
  have hLp (i : Fin (n + 2)) : MemLp (B i) 2 μ := (hB i).memLp (memLp_id_gaussianReal 2)
  have hmeas (i : Fin (n + 2)) : AEMeasurable (B i) μ := (hB i).aemeasurable
  have hind : iIndepFun B μ := by
    apply (iIndepFun_iff_map_fun_eq_pi_map hmeas).2
    rw [toda_row_lift_affine_brownian_vector_law n W hW 1]
    congr 1
    funext i
    exact ((hB i).map_eq).symm
  -- Independence kills off-diagonal products; each unit-time marginal has variance one.
  refine ⟨(hLp j).integrable_mul (hLp k), ?_⟩
  by_cases hjk : j = k
  · subst k
    simp only [ite_true]
    have hmoment : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral (X := fun x : ℝ => x) (by fun_prop)] at hv
      simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hv
    have h := (hB j).integral_comp
      ((continuous_id.pow 2).aestronglyMeasurable :
        AEStronglyMeasurable (fun x : ℝ => x ^ 2) (gaussianReal 0 1))
    simpa only [B, μ, Function.comp_apply, Pi.pow_apply, id_eq, pow_two, ← pow_two, hmoment] using h
  · simp only [hjk, ite_false]
    have hc (i : Fin (n + 2)) : (∫ a, B i a ∂μ) = 0 := by
      have h := (hB i).integral_comp
        (aestronglyMeasurable_id : AEStronglyMeasurable id (gaussianReal 0 1))
      simpa only [Function.comp_apply, id_eq, integral_id_gaussianReal] using h
    rw [(hind.indepFun hjk).integral_fun_mul_eq_mul_integral
      (hLp j).aestronglyMeasurable (hLp k).aestronglyMeasurable, hc, zero_mul]

/-- The exact covariance contraction of the free driver in
`toda_row_lift_diffusion_generator`, including both mixed terms; see
`runs/KM-PROVE-TODA-COMPACT-AFFINE/r3-fast/result.md`. -/
theorem toda_row_lift_affine_brownian_quadratic_moment (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (Q : (TodaState (n + 1) × TodaState n) →L[ℝ]
      (TodaState (n + 1) × TodaState n) →L[ℝ] ℝ) :
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let Z := fun (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      ((Fin.snoc (fun i => a.1 i 1) (a.2 1) : TodaState (n + 1)),
        (fun i => a.1 i 1 : TodaState n))
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : TodaState (n + 1)), (0 : TodaState n))
    let Y := fun i : Fin (n + 1) => ((0 : TodaState (n + 1)), (Pi.single i 1 : TodaState n))
    Integrable (fun a => Q (Z a) (Z a)) μ ∧
      (∫ a, Q (Z a) (Z a) ∂μ) =
        (∑ i : Fin (n + 1), Q (X i.castSucc + Y i) (X i.castSucc + Y i)) +
          Q (X (Fin.last (n + 1))) (X (Fin.last (n + 1))) := by
  classical
  intro μ Z X Y
  let B := fun (i : Fin (n + 2)) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
    Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) a.1 a.2 i 1
  let C : Fin (n + 2) → TodaState (n + 1) × TodaState n := Fin.snoc (fun i : Fin (n + 1) => X i.castSucc + Y i) (X (Fin.last (n + 1)))
  have hcov (j k : Fin (n + 2)) := toda_row_lift_affine_brownian_driver_covariance n W hW j k
  have hreconstruct (a : InputPaths n × C(ℝ≥0, ℝ)) :
      Z a = (∑ j, B j a • C j) := by
    have hbase : Z a = (∑ j, B j a • X j) + ∑ i, B i.castSucc a • Y i := by
      apply Prod.ext
      · funext j
        cases j using Fin.lastCases with
        | last => simp [Z, B, X, Y, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        | cast i => simp [Z, B, X, Y, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · funext i
        simp [Z, B, X, Y, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hbase]
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [C, Fin.snoc_castSucc, Fin.snoc_last, smul_add, Finset.sum_add_distrib]
    abel
  have hexp (a : InputPaths n × C(ℝ≥0, ℝ)) : Q (Z a) (Z a) =
      ∑ j, ∑ k, (B j a * B k a) * Q (C k) (C j) := by
    -- Bilinearity expands the shared coordinate drivers into every ordered cross term.
    rw [hreconstruct]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hint (j k : Fin (n + 2)) :
      Integrable (fun a => (B j a * B k a) * Q (C k) (C j)) μ :=
    (hcov j k).1.mul_const _
  have hsum : Integrable (fun a => ∑ j, ∑ k, (B j a * B k a) * Q (C k) (C j)) μ :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k
  refine ⟨hsum.congr (Filter.Eventually.of_forall fun a => (hexp a).symm), ?_⟩
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hint j k)]
  simp_rw [integral_finsetSum _ (fun k _ => hint _ k), integral_mul_const]
  have he (j k : Fin (n + 2)) : (∫ a, B j a * B k a ∂μ) = if j = k then 1 else 0 := (hcov j k).2
  simp_rw [he]
  simp only [ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_castSucc]
  simp only [C, Fin.snoc_castSucc, Fin.snoc_last]

end PathLaws.Polymer.OCY
