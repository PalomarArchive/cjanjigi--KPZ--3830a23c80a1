module

public import KPZHorizon.InputsLaw
public import KPZHorizon.Frozen.BurkeCut.PastOutputIncrementSigma
public import KPZHorizon.Frozen.BurkeCut.FutureWorkloadSigma
public import PathLaws.Queues.FutureWorkload
public import PathLaws.Brownian.DriftedLaws
public import PathLaws.Brownian.MaximalTail
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! H `thm:ocy`, cut clause, with KH-E56 and KH-E57. -/

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.Queues
open scoped Topology

universe u

namespace KPZHorizon.BurkeCut

private instance (y : ℝ) : LocallyCompactSpace (Ici y) :=
  isClosed_Ici.locallyCompactSpace

private theorem brownian_right_slope
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → C(ℝ, ℝ)) (m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P 1 m) :
    ∀ᵐ ω ∂P, Tendsto (fun x : ℝ => B ω x / x) atTop (𝓝 m) := by
  let W : Ω → C(ℝ, ℝ) := fun ω => B ω - linearDriftPath m
  have hW : IsTwoSidedBrownianReal W P := by
    simpa only [Real.sqrt_one, inv_one, one_smul] using hB.2
  have hg := brownian_two_sided_ae_linear_growth_provider P
    (fun _ : Fin 1 => W) (fun _ => hW.1) (fun _ => hW.2.1)
  filter_upwards [hg] with ω hω
  -- The linear bound for every positive epsilon gives sublinearity.
  have hlim : Tendsto (fun x : ℝ => W ω x / x) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R, hR⟩ := (hω (ε / 2) (half_pos hε)).1
    filter_upwards [eventually_ge_atTop (max (R : ℝ) 1)] with x hx
    have hxpos : 0 < x := zero_lt_one.trans_le ((le_max_right _ _).trans hx)
    have hr : (R : ℝ) ≤ |x| := by
      rw [abs_of_pos hxpos]
      exact (le_max_left _ _).trans hx
    rw [Real.dist_eq, sub_zero, abs_div]
    exact ((div_le_iff₀ (abs_pos.mpr hxpos.ne')).mpr (hR 0 x hr)).trans_lt
      (half_lt_self hε)
  -- Restore the deterministic drift.
  have hs := hlim.add_const m
  rw [zero_add] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change (B ω x - m * x) / x + m = B ω x / x
  field_simp [hx.ne']
  ring

private theorem future_domain_of_right_slopes (β : PositiveTemperature) (p : QueueInput β)
    (a b : ℝ) (hab : a < b)
    (hB : Tendsto (fun x : ℝ => p.1.1 x / x) atTop (𝓝 a))
    (hY : Tendsto (fun x : ℝ => p.1.2 x / x) atTop (𝓝 b)) :
    queue_future_domain β p := by
  have hgap : Tendsto (fun x : ℝ => (p.1.2 x - p.1.1 x) / x)
      atTop (𝓝 (b - a)) := by
    simpa only [sub_div] using hY.sub hB
  have he : ∀ᶠ x : ℝ in atTop, 1 ≤ queueWeight β p.1.1 p.1.2 x := by
    filter_upwards [hgap.eventually (lt_mem_nhds (sub_pos.mpr hab)),
      eventually_gt_atTop (0 : ℝ)] with x hx hxpos
    have hdiff : 0 ≤ p.1.2 x - p.1.1 x :=
      ((div_pos_iff_of_pos_right hxpos).mp hx).le
    exact Real.one_le_exp (mul_nonneg β.2.le hdiff)
  obtain ⟨R, hR⟩ := eventually_atTop.mp he
  let A := queueWeightIntegral β p
  have hAd (x : ℝ) : HasDerivAt A (queueWeight β p.1.1 p.1.2 x) x :=
    hasDerivAt_integral_Iic (continuous_queueWeight β p.1.1 p.1.2)
      (fun y => (p.2.2 y).2.1) x
  -- Beyond R the primitive has derivative at least one.
  have hbound (x : ℝ) (hx : R ≤ x) : x - R ≤ A x - A R := by
    have h := (convex_Ici R).mul_sub_le_image_sub_of_le_deriv
      (fun z _ => (hAd z).continuousAt.continuousWithinAt)
      (fun z _ => (hAd z).differentiableAt.differentiableWithinAt)
      (C := 1) (fun z hz => by
        rw [(hAd z).deriv]
        exact hR z (interior_subset hz)) R le_rfl x hx hx
    simpa only [one_mul] using h
  -- Its linear lower bound tends to infinity.
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop (max R (M + R - A R))] with x hx
  have hb := hbound x ((le_max_left _ _).trans hx)
  have hm := (le_max_right R (M + R - A R)).trans hx
  change M ≤ A x
  linarith only [hb, hm]

private def futureIncrements (y : ℝ) (p : PinnedPath × PinnedPath) :
    C(Ici y, ℝ × ℝ) :=
  ⟨fun t => (p.1 t - p.1 y, p.2 t - p.2 y), by fun_prop⟩

private theorem measurable_futureIncrements (y : ℝ) : Measurable (futureIncrements y) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun p : PinnedPath × PinnedPath =>
    (p.1 t - p.1 y, p.2 t - p.2 y))
  fun_prop

private theorem coe_comap (y : ℝ) :
    MeasurableSpace.comap (fun f : C(Ici y, ℝ × ℝ) => (f : Ici y → ℝ × ℝ))
      inferInstance = (inferInstance : MeasurableSpace C(Ici y, ℝ × ℝ)) := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp, Function.comp_def]
  exact ContinuousMap.measurableSpace_eq_iSup_comap_eval.symm

private theorem brownian_cut_indep
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B Y : Ω → PinnedPath) (a b : ℝ)
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a)
    (hY : is_two_sided_brownian_with_drift (fun ω => (Y ω).1) P 1 b)
    (hi : IndepFun B Y P) (y : ℝ) :
    IndepFun (fun (ω : Ω) (x : Iic y) =>
      (B ω x - B ω y, Y ω x - Y ω y))
      (fun ω => futureIncrements y (B ω, Y ω)) P := by
  let X := fun ω => reanchorPath y (B ω).1
  let Z := fun ω => reanchorPath y (Y ω).1
  have hX := is_two_sided_brownian_with_drift_reanchor_provider P _ 1 a hB y
  have hZ := is_two_sided_brownian_with_drift_reanchor_provider P _ 1 b hY y
  have hiXZ : IndepFun X Z P := hi.comp
    ((continuous_reanchorPath_provider y).measurable.comp measurable_subtype_coe)
    ((continuous_reanchorPath_provider y).measurable.comp measurable_subtype_coe)
  have hgX := ((is_two_sided_brownian_with_drift_iff_gaussian_provider P X 1 a
    zero_lt_one).mp hX).1
  have hgZ := ((is_two_sided_brownian_with_drift_iff_gaussian_provider P Z 1 b
    zero_lt_one).mp hZ).1
  have hj := is_gaussian_process_joint_of_independent_paths hgX hgZ hiXZ
  let past : (Iic y ⊕ Iic y) → Ω → ℝ :=
    Sum.elim (fun t ω => X ω (t - y)) (fun t ω => Z ω (t - y))
  let future : (Ici y ⊕ Ici y) → Ω → ℝ :=
    Sum.elim (fun t ω => X ω (t - y)) (fun t ω => Z ω (t - y))
  have hjoint : IsGaussianProcess (Sum.elim past future) P := by
    convert hj.comp_right (Sum.elim
      (Sum.map (fun t : Iic y => (t : ℝ) - y) (fun t : Iic y => (t : ℝ) - y))
      (Sum.map (fun t : Ici y => (t : ℝ) - y) (fun t : Ici y => (t : ℝ) - y))) using 1
    funext i
    rcases i with i | i <;> rcases i with i | i <;> rfl
  -- The Brownian covariance vanishes between opposite reanchored half-lines.
  have hc (r s v w t u : ℝ) (ht : t ≤ 0) (hu : 0 ≤ u) :
      cov[fun ω => r * X ω t + s * Z ω t,
        fun ω => v * X ω u + w * Z ω u; P] = 0 := by
    rw [brownian_linear_combination_covariance hX hZ hiXZ,
      twoSidedBrownianCovariance, abs_of_nonpos ht, abs_of_nonneg hu,
      abs_of_nonpos (sub_nonpos.mpr (ht.trans hu))]
    ring
  have hhalf : IndepFun (fun ω t => past t ω) (fun ω t => future t ω) P := by
    apply hjoint.indepFun_of_covariance_eq_zero
      (fun t => hjoint.hasGaussianLaw_eval (.inl t) |>.aemeasurable)
      (fun t => hjoint.hasGaussianLaw_eval (.inr t) |>.aemeasurable)
    intro s t
    rcases s with s | s <;> rcases t with t | t
    · simpa only [past, future, Sum.elim_inl, one_mul, zero_mul, add_zero] using
        hc 1 0 1 0 (s - y) (t - y) (sub_nonpos.mpr s.2) (sub_nonneg.mpr t.2)
    · simpa only [past, future, Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul,
        add_zero, zero_add] using
        hc 1 0 0 1 (s - y) (t - y) (sub_nonpos.mpr s.2) (sub_nonneg.mpr t.2)
    · simpa only [past, future, Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul,
        add_zero, zero_add] using
        hc 0 1 1 0 (s - y) (t - y) (sub_nonpos.mpr s.2) (sub_nonneg.mpr t.2)
    · simpa only [past, future, Sum.elim_inr, one_mul, zero_mul, zero_add] using
        hc 0 1 0 1 (s - y) (t - y) (sub_nonpos.mpr s.2) (sub_nonneg.mpr t.2)
  -- Regroup the two coordinates, and use the evaluation sigma-field of continuous paths.
  have hpair := hhalf.comp
    (φ := fun f => fun t : Iic y => (f (.inl t), f (.inr t)))
    (ψ := fun f => fun t : Ici y => (f (.inl t), f (.inr t)))
    (by fun_prop) (by fun_prop)
  have heq : (fun ω t => (future (.inl t) ω, future (.inr t) ω)) =
      fun ω => (futureIncrements y (B ω, Y ω) : Ici y → ℝ × ℝ) := by
    funext ω t
    simp only [future, Sum.elim_inl, Sum.elim_inr, X, Z, reanchorPath,
      ContinuousMap.coe_mk, sub_add_cancel, futureIncrements]
  have heqp : (fun ω t => (past (.inl t) ω, past (.inr t) ω)) =
      fun ω (t : Iic y) => (B ω t - B ω y, Y ω t - Y ω y) := by
    funext ω t
    simp only [past, Sum.elim_inl, Sum.elim_inr, X, Z, reanchorPath,
      ContinuousMap.coe_mk, sub_add_cancel]
  change IndepFun (fun ω t => (past (.inl t) ω, past (.inr t) ω))
    (fun ω t => (future (.inl t) ω, future (.inr t) ω)) P at hpair
  rw [heq, heqp] at hpair
  have he : MeasurableSpace.comap
      (fun ω => (futureIncrements y (B ω, Y ω) : Ici y → ℝ × ℝ)) inferInstance =
      MeasurableSpace.comap (fun ω => futureIncrements y (B ω, Y ω)) inferInstance := by
    change MeasurableSpace.comap
      ((fun f : C(Ici y, ℝ × ℝ) => (f : Ici y → ℝ × ℝ)) ∘
        (fun ω => futureIncrements y (B ω, Y ω))) _ = _
    rw [← MeasurableSpace.comap_comp, coe_comap y]
  change Indep _ _ P at hpair ⊢
  rw [he] at hpair
  exact hpair

private noncomputable def futureKernel {y : ℝ} (β : PositiveTemperature)
    (f : C(Ici y, ℝ × ℝ)) (t u : Ici y) : ℝ :=
  Real.exp (-β.1 * ((f u).2 - (f u).1 - ((f t).2 - (f t).1)))

private theorem queue_future_representation (β : PositiveTemperature) (p : QueueInput β)
    (hf : queue_future_domain β p) (R D : PinnedPath) (Q : C(ℝ, ℝ))
    (hR : ∀ s, R s = r β p s) (hD : ∀ s, D s = d β p s)
    (hQ : ∀ s, Q s = q β p s) (y : ℝ) (t : Ici y) :
    IntegrableOn (fun u => futureKernel β (futureIncrements y (R, D)) t
      ⟨max y u, le_max_left _ _⟩) (Ici (t : ℝ)) ∧
    Q t = β.1⁻¹ * Real.log (∫ u in Ici (t : ℝ),
      futureKernel β (futureIncrements y (R, D)) t ⟨max y u, le_max_left _ _⟩) := by
  have hk (u : ℝ) (hu : u ∈ Ici (t : ℝ)) :
      futureKernel β (futureIncrements y (R, D)) t ⟨max y u, le_max_left _ _⟩ =
        futureWorkloadKernel β p t u := by
    unfold futureKernel futureIncrements futureWorkloadKernel queueOutputDifference
    simp only [ContinuousMap.coe_mk, max_eq_right (t.2.trans hu), hD, hR]
    congr 2
    ring
  have hid := PathLaws.Queues.FutureWorkload.integrable_representation β p hf t
  have he : (∫ u in Ici (t : ℝ), futureKernel β (futureIncrements y (R, D)) t
      ⟨max y u, le_max_left _ _⟩) = Real.exp (β.1 * q β p t) := by
    rw [setIntegral_congr_fun measurableSet_Ici hk, ← hid.2]
  refine ⟨hid.1.congr_fun (fun u hu => (hk u hu).symm) measurableSet_Ici, ?_⟩
  rw [he, Real.log_exp, hQ, ← mul_assoc, inv_mul_cancel₀ β.2.ne', one_mul]

private theorem workload_cut_indep
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveTemperature) (R D : Ω → PinnedPath) (Q : Ω → C(ℝ, ℝ)) (y : ℝ)
    (hi : IndepFun (fun (ω : Ω) (x : Iic y) =>
      (R ω x - R ω y, D ω x - D ω y))
      (fun ω => futureIncrements y (R ω, D ω)) P)
    (hr : ∀ᵐ ω ∂P, ∃ p : QueueInput β, queue_future_domain β p ∧
      (∀ s, R ω s = r β p s) ∧ (∀ s, D ω s = d β p s) ∧
      ∀ s, Q ω s = q β p s) :
    Indep (pastOutputIncrementSigma R D y) (futureWorkloadSigma Q y) P := by
  -- The full future workload is recovered from the future output path.
  have hi' := hi.comp measurable_id
    (ψ := fun f (t : Ici y) => β.1⁻¹ * Real.log (∫ u in Ici (t : ℝ),
      futureKernel β f t ⟨max y u, le_max_left _ _⟩)) (Measurable.of_eval fun t => by
        have hc : Continuous (fun z : C(Ici y, ℝ × ℝ) × ℝ =>
            futureKernel β z.1 t ⟨max y z.2, le_max_left _ _⟩) := by
          unfold futureKernel
          fun_prop
        -- The parameter-integral theorem handles truncation; continuous-path
        -- evaluation sigma-fields handle the dense-evaluation passage.
        exact measurable_const.mul
          (hc.measurable.stronglyMeasurable.integral_prod_right'
            (ν := volume.restrict (Ici (t : ℝ)))).measurable.log)
  have he : (fun ω (t : Ici y) => β.1⁻¹ * Real.log
      (∫ u in Ici (t : ℝ), futureKernel β (futureIncrements y (R ω, D ω)) t
        ⟨max y u, le_max_left _ _⟩)) =ᵐ[P] fun ω (t : Ici y) => Q ω t := by
    filter_upwards [hr] with ω hω
    obtain ⟨p, hf, hR, hD, hQ⟩ := hω
    funext t
    exact (queue_future_representation β p hf (R ω) (D ω) (Q ω)
      hR hD hQ y t).2.symm
  exact hi'.congr (EventuallyEq.rfl) he

/-- H `thm:ocy`, KH-E56–57: the reanchored past output increments are independent
of the entire future workload at every deterministic cut. -/
theorem cut_independence
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveTemperature) (a b : ℝ) (hab : a < b)
    (B Y : Ω → PinnedPath)
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a)
    (hY : is_two_sided_brownian_with_drift (fun ω => (Y ω).1) P 1 b)
    (hInd : IndepFun B Y P) :
    ∃ (R D : Ω → PinnedPath) (Q : Ω → C(ℝ, ℝ)),
      (AEMeasurable R P ∧ AEMeasurable D P ∧ AEMeasurable Q P) ∧
      (∀ᵐ ω ∂P,
        is_r β (B ω) (Y ω) (R ω) ∧ is_d β (B ω) (Y ω) (D ω) ∧
          is_q β (B ω) (Y ω) (Q ω)) ∧
      ∀ y : ℝ, Indep (pastOutputIncrementSigma R D y) (futureWorkloadSigma Q y) P := by
  classical
  -- Retain the shared outputs supplied by the sealed full two-sided pair law.
  obtain ⟨R, D, hg, hlaw⟩ := burke_product_law_provider P β a b hab B Y hB hY hInd
  have hmB : AEMeasurable B P := hlaw.aemeasurable_snd.fst
  have hmY : AEMeasurable Y P := hlaw.aemeasurable_snd.snd
  have hdom : ∀ᵐ ω ∂P, queue_domain (B ω) (Y ω) := by
    filter_upwards [hg] with ω hω
    obtain ⟨p, hp, _⟩ := hω.1
    simpa only [hp] using p.2.1
  -- Use the Borel queue map to choose the workload on the same input space.
  obtain ⟨qm, _, _, hmaps, hqm, _, _⟩ := queue_maps_measurable_provider β
  let qext : (PinnedPath × PinnedPath) → C(ℝ, ℝ) := fun p =>
    if h : queue_domain p.1 p.2 then qm ⟨p, h⟩ else 0
  have hqext : Measurable qext :=
    hqm.dite measurable_const measurableSet_queue_domain_provider
  let Q : Ω → C(ℝ, ℝ) := fun ω => qext (B ω, Y ω)
  have hQ : AEMeasurable Q P := hqext.comp_aemeasurable (hmB.prodMk hmY)
  have hqgraph : ∀ᵐ ω ∂P, is_q β (B ω) (Y ω) (Q ω) := by
    filter_upwards [hdom] with ω hω
    simpa only [Q, qext, dite_eq_left hω] using (hmaps ⟨(B ω, Y ω), hω⟩).1
  -- Right slopes a < b make the cumulative past weight diverge to infinity.
  have hrightB := brownian_right_slope P (fun ω => (B ω).1) a hB
  have hrightY := brownian_right_slope P (fun ω => (Y ω).1) b hY
  have hrep : ∀ᵐ ω ∂P, ∃ p : QueueInput β, queue_future_domain β p ∧
      (∀ s, R ω s = r β p s) ∧ (∀ s, D ω s = d β p s) ∧
      ∀ s, Q ω s = q β p s := by
    filter_upwards [hg, hqgraph, hrightB, hrightY] with ω hω hq hb hy
    obtain ⟨p, hp, hr⟩ := hω.1
    obtain ⟨pd, hpd, hd⟩ := hω.2
    obtain ⟨pq, hpq, hq⟩ := hq
    have hpd' : pd = p := Subtype.ext (hpd.trans hp.symm)
    have hpq' : pq = p := Subtype.ext (hpq.trans hp.symm)
    subst pd
    subst pq
    refine ⟨p, future_domain_of_right_slopes β p a b hab ?_ ?_, hr, hd, hq⟩
    · simpa only [hp] using hb
    · simpa only [hp] using hy
  refine ⟨R, D, Q, ⟨hlaw.aemeasurable_fst.fst, hlaw.aemeasurable_fst.snd, hQ⟩,
    ?_, ?_⟩
  · filter_upwards [hg, hqgraph] with ω hω hq
    exact ⟨hω.1, hω.2, hq⟩
  intro y
  -- Transport the opposing half-path independence by the full output pair law.
  have hmap : Measurable (fun p : PinnedPath × PinnedPath =>
      ((fun x : Iic y => (p.1 x - p.1 y, p.2 x - p.2 y)),
        futureIncrements y p)) := by
    exact (Measurable.of_eval (fun _ => by fun_prop)).prodMk
      (measurable_futureIncrements y)
  have hi := indepFun_of_identDistrib_pair
    (brownian_cut_indep P B Y a b hB hY hInd y) (hlaw.symm.comp hmap)
  exact workload_cut_indep P β R D Q y hi hrep

end KPZHorizon.BurkeCut
