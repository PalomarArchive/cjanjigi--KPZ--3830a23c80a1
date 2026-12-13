module

public import KPZErgodicity.Main.Busemann.CesaroDenseRecovery
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! Measurable truncated recovery integrals for future-pair readouts. -/

open MeasureTheory Filter

namespace KPZErgodicity

/-- The recovery integrand in positive time-gap coordinates, as in `measurableSet_futurePair_recovery`. -/
noncomputable def futurePairGapIntegrand (T : ℝ) (p : FutureGreenCocycle T)
    (a : Fin 5 → ℝ) (w : ℝ) : ℝ :=
  p.1 ⟨⟨(T + Real.exp (a 0), w, T + Real.exp (a 0) + Real.exp (a 2), a 4),
      lt_add_of_pos_right _ (Real.exp_pos _)⟩,
      le_add_of_nonneg_right (Real.exp_pos _).le⟩ *
    Real.exp (p.2 ((⟨T + Real.exp (a 1), le_add_of_nonneg_right (Real.exp_pos _).le⟩, a 3),
      (⟨T + Real.exp (a 0), le_add_of_nonneg_right (Real.exp_pos _).le⟩, w)))

/-- The exponential cocycle target in positive time-gap coordinates, as in `finite_start_recovery_provider`. -/
noncomputable def futurePairGapTarget (T : ℝ) (p : FutureGreenCocycle T) (a : Fin 5 → ℝ) : ℝ :=
  Real.exp (p.2 ((⟨T + Real.exp (a 1), le_add_of_nonneg_right (Real.exp_pos _).le⟩, a 3),
    (⟨T + Real.exp (a 0) + Real.exp (a 2),
      (le_add_of_nonneg_right (Real.exp_pos _).le).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)⟩, a 4)))

private theorem continuous_gapIntegrand (T : ℝ) (p : FutureGreenCocycle T) :
    Continuous (fun q : (Fin 5 → ℝ) × ℝ => futurePairGapIntegrand T p q.1 q.2) := by
  -- Exponential gaps make the ordered readout map continuous everywhere.
  unfold futurePairGapIntegrand
  apply Continuous.mul
  · apply p.1.continuous.comp
    fun_prop
  · apply Real.continuous_exp.comp
    apply p.2.continuous.comp
    fun_prop

private theorem continuous_gapTarget (T : ℝ) (p : FutureGreenCocycle T) :
    Continuous (futurePairGapTarget T p) := by
  -- The cocycle target is a continuous evaluation at the same coordinates.
  unfold futurePairGapTarget
  apply Real.continuous_exp.comp
  apply p.2.continuous.comp
  fun_prop

private theorem continuous_gapIntegral (T : ℝ) (p : FutureGreenCocycle T) (m : ℕ) :
    Continuous (fun a : Fin 5 → ℝ =>
      ∫ w in Set.Icc (-(m : ℝ)) (m : ℝ), futurePairGapIntegrand T p a w) := by
  -- A compact spatial interval permits continuous parameter integration.
  exact continuous_parametric_integral_of_continuous (continuous_gapIntegrand T p)
    isCompact_Icc

/-- The compact truncations in `finite_start_recovery_provider` are integrable
for every future pair and positive-gap parameter. -/
theorem futurePairGapIntegrand_integrableOn (T : ℝ) (p : FutureGreenCocycle T)
    (a : Fin 5 → ℝ) (m : ℕ) :
    IntegrableOn (futurePairGapIntegrand T p a) (Set.Icc (-(m : ℝ)) (m : ℝ)) := by
  -- Continuity on the compact interval gives the needed local integrability.
  exact ((continuous_gapIntegrand T p).comp (continuous_const.prodMk continuous_id))
    |>.continuousOn.integrableOn_compact isCompact_Icc

/-- A truncated future-pair recovery integral is measurable, by the joint
readout continuity used in `measurableSet_futurePair_recovery`. -/
theorem measurable_futurePair_truncated_recovery (T r s t x y : ℝ)
    (hTr : T ≤ r) (hTs : T ≤ s) (hrt : r < t) (m : ℕ) :
    Measurable (fun p : FutureGreenCocycle T =>
      ∫ w in Set.Icc (-(m : ℝ)) (m : ℝ),
        p.1 ⟨⟨(r,w,t,y), hrt⟩, hTr⟩ *
          Real.exp (p.2 ((⟨s,hTs⟩,x),(⟨r,hTr⟩,w)))) := by
  -- Joint evaluation is continuous on the locally compact future domains.
  let : LocallyCompactSpace GreensCDRP.strictTimeOrderedQuadruples :=
    (isOpen_lt continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  let : LocallyCompactSpace (BrownianFutureGreenDomain T) :=
    (isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
  let : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace
  have hf : Continuous (fun q : FutureGreenCocycle T × ℝ =>
      q.1.1 ⟨⟨(r,q.2,t,y), hrt⟩, hTr⟩ *
        Real.exp (q.1.2 ((⟨s,hTs⟩,x),(⟨r,hTr⟩,q.2)))) := by
    apply Continuous.mul
    · exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk (by fun_prop))
    · apply Real.continuous_exp.comp
      exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (by fun_prop))
  -- Integration against the restricted spatial measure preserves measurability.
  exact hf.measurable.stronglyMeasurable.integral_prod_right'.measurable

/-- Countable uniform convergence tests for truncated future-pair integrals are
measurable, using `measurable_futurePair_truncated_recovery`. -/
theorem measurableSet_futurePair_truncated_uniform {ι : Type*} [Countable ι]
    (T : ℝ) (r s t x y : ι → ℝ)
    (hTr : ∀ i, T ≤ r i) (hTs : ∀ i, T ≤ s i)
    (hrt : ∀ i, r i < t i) :
    MeasurableSet {p : FutureGreenCocycle T | ∀ k : ℕ, ∃ N : ℕ,
      ∀ m : ℕ, N ≤ m → ∀ i : ι,
        |(∫ w in Set.Icc (-(m : ℝ)) (m : ℝ),
          p.1 ⟨⟨(r i,w,t i,y i), hrt i⟩, hTr i⟩ *
            Real.exp (p.2 ((⟨s i,hTs i⟩,x i),(⟨r i,hTr i⟩,w)))) -
          Real.exp (p.2 ((⟨s i,hTs i⟩,x i),
            (⟨t i,(hTr i).trans (hrt i).le⟩,y i)))| ≤ 1 / ((k : ℝ) + 1)} := by
  -- The quantifiers range over countable types, so each test stays measurable.
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter; intro k
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion; intro N
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter; intro m
  by_cases h : N ≤ m
  · simp only [h, true_implies]
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter; intro i
    apply measurableSet_le _ measurable_const
    apply Measurable.abs
    apply Measurable.sub
    · exact measurable_futurePair_truncated_recovery T (r i) (s i) (t i) (x i) (y i)
        (hTr i) (hTs i) (hrt i) m
    · exact ((ContinuousMap.measurable_eval _).comp measurable_snd).exp
  · simp only [h, false_implies, Set.ofPred_true]
    exact MeasurableSet.univ

/-- Compact uniform tests for `finite_start_recovery_provider`, written at
rational positive-gap coordinates in each closed ball. -/
def futurePairGapUniform (T : ℝ) : Set (FutureGreenCocycle T) :=
  {p | ∀ n k : ℕ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    ∀ q : Fin 5 → ℚ, (fun i => (q i : ℝ)) ∈ Metric.closedBall 0 (n : ℝ) →
      IntegrableOn (futurePairGapIntegrand T p (fun i => q i))
          (Set.Icc (-(m : ℝ)) (m : ℝ)) ∧
      |(∫ w in Set.Icc (-(m : ℝ)) (m : ℝ),
        futurePairGapIntegrand T p (fun i => q i) w) -
          futurePairGapTarget T p (fun i => q i)| ≤ 1 / ((k : ℝ) + 1)}

/-- The compact uniform tests are measurable by
`measurableSet_futurePair_truncated_uniform`. -/
theorem measurableSet_futurePairGapUniform (T : ℝ) :
    MeasurableSet (futurePairGapUniform T) := by
  -- The rational points in each ball form a countable subtype.
  rw [futurePairGapUniform, Set.ofPred_forall]
  apply MeasurableSet.iInter; intro n
  simp_rw [futurePairGapIntegrand_integrableOn, true_and]
  let I := {q : Fin 5 → ℚ | (fun i => (q i : ℝ)) ∈ Metric.closedBall 0 (n : ℝ)}
  let a : I → Fin 5 → ℝ := fun q i => q.1 i
  have h := measurableSet_futurePair_truncated_uniform T
    (fun q : I => T + Real.exp (a q 0))
    (fun q : I => T + Real.exp (a q 1))
    (fun q : I => T + Real.exp (a q 0) + Real.exp (a q 2))
    (fun q : I => a q 3) (fun q : I => a q 4)
    (fun _ => le_add_of_nonneg_right (Real.exp_pos _).le)
    (fun _ => le_add_of_nonneg_right (Real.exp_pos _).le)
    (fun _ => lt_add_of_pos_right _ (Real.exp_pos _))
  convert h using 1
  ext p
  simp only [Set.mem_ofPred_eq, futurePairGapIntegrand, futurePairGapTarget, I, a,
    Subtype.forall]

/-- Dini's theorem supplies the compact tests for the continuous readouts of
`finite_start_recovery_provider` when their truncated masses increase to the target. -/
theorem futurePairGapUniform_of_tendsto (T : ℝ) (p : FutureGreenCocycle T)
    (hmono : ∀ a : Fin 5 → ℝ, Monotone (fun m : ℕ =>
      ∫ w in Set.Icc (-(m : ℝ)) (m : ℝ), futurePairGapIntegrand T p a w))
    (hlim : ∀ a : Fin 5 → ℝ, Filter.Tendsto (fun m : ℕ =>
      ∫ w in Set.Icc (-(m : ℝ)) (m : ℝ), futurePairGapIntegrand T p a w)
        Filter.atTop (nhds (futurePairGapTarget T p a))) :
    p ∈ futurePairGapUniform T := by
  intro n k
  -- Dini upgrades pointwise monotone convergence on each compact ball.
  have hu := Monotone.tendstoUniformlyOn_of_forall_tendsto
    (isCompact_closedBall (0 : Fin 5 → ℝ) (n : ℝ))
    (fun m => (continuous_gapIntegral T p m).continuousOn)
    (fun a _ => hmono a) (continuous_gapTarget T p).continuousOn
    (fun a _ => hlim a)
  have he : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hu) _ he)
  refine ⟨N, ?_⟩
  intro m hm q hq
  have h := hN m hm (fun i => (q i : ℝ)) hq
  rw [Real.dist_eq, abs_sub_comm] at h
  exact ⟨futurePairGapIntegrand_integrableOn T p _ m, h.le⟩

/-- The rational compact tests imply pointwise convergence at every real
positive-gap coordinate, using the continuous readouts of
`measurableSet_futurePair_recovery`. -/
theorem futurePairGapUniform_tendsto (T : ℝ) (p : FutureGreenCocycle T)
    (hp : p ∈ futurePairGapUniform T) (a : Fin 5 → ℝ) :
    Filter.Tendsto (fun m : ℕ =>
      ∫ w in Set.Icc (-(m : ℝ)) (m : ℝ), futurePairGapIntegrand T p a w)
        Filter.atTop (nhds (futurePairGapTarget T p a)) := by
  -- Choose a ball whose interior contains the real parameter.
  obtain ⟨n, hn⟩ := exists_nat_gt ‖a‖
  have ha : a ∈ Metric.ball (0 : Fin 5 → ℝ) (n : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hn
  have hd : DenseRange (fun q : Fin 5 → ℚ => fun i => (q i : ℝ)) := by
    exact DenseRange.piMap (fun _ => Rat.denseRange_cast)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hp n k
  refine ⟨N, ?_⟩
  intro m hm
  -- The residual inequality is closed, and holds on the dense rational points
  -- inside the ball, so it also holds at the chosen interior point.
  let E : Set (Fin 5 → ℝ) := {b |
    |(∫ w in Set.Icc (-(m : ℝ)) (m : ℝ), futurePairGapIntegrand T p b w) -
      futurePairGapTarget T p b| ≤ 1 / ((k : ℝ) + 1)}
  have hclosed : IsClosed E := isClosed_le
    ((continuous_gapIntegral T p m).sub (continuous_gapTarget T p) |>.abs)
    continuous_const
  have hsub : (fun q : Fin 5 → ℚ => fun i => (q i : ℝ)) ''
      ((fun q : Fin 5 → ℚ => fun i => (q i : ℝ)) ⁻¹'
        Metric.ball (0 : Fin 5 → ℝ) (n : ℝ)) ⊆ E := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hN m hm q (Metric.ball_subset_closedBall hq)).2
  have haE : a ∈ E := closure_minimal hsub hclosed
    (hd.subset_closure_image_preimage_of_isOpen Metric.isOpen_ball ha)
  rw [Real.dist_eq]
  exact lt_of_le_of_lt haE hk

/-- Nonnegative readouts satisfying the compact tests have the integrable
mass and exponential target in `finite_start_recovery_provider`. -/
theorem futurePairGapUniform_integral (T : ℝ) (p : FutureGreenCocycle T)
    (hp : p ∈ futurePairGapUniform T) (a : Fin 5 → ℝ)
    (hnonneg : ∀ w, 0 ≤ futurePairGapIntegrand T p a w) :
    Integrable (futurePairGapIntegrand T p a) ∧
      (∫ w, futurePairGapIntegrand T p a w) = futurePairGapTarget T p a := by
  -- The expanding compact intervals cover the real line almost everywhere.
  have hcover : AECover (volume : Measure ℝ) Filter.atTop
      (fun m : ℕ => Set.Icc (-(m : ℝ)) (m : ℝ)) :=
    aecover_Icc (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have hc : Continuous (futurePairGapIntegrand T p a) :=
    (continuous_gapIntegrand T p).comp (continuous_const.prodMk continuous_id)
  have hi : ∀ m : ℕ, IntegrableOn (futurePairGapIntegrand T p a)
      (Set.Icc (-(m : ℝ)) (m : ℝ)) :=
    fun _ => hc.continuousOn.integrableOn_compact isCompact_Icc
  have ht := futurePairGapUniform_tendsto T p hp a
  -- Bounded nonnegative truncated masses give integrability and identify the mass.
  exact ⟨hcover.integrable_of_integral_tendsto_of_nonneg_ae _ hi
      (Filter.Eventually.of_forall hnonneg) ht,
    hcover.integral_eq_of_tendsto_of_nonneg_ae _
      (Filter.Eventually.of_forall hnonneg) hi ht⟩

/-- Countable nonnegativity tests for the readout in
`measurableSet_futurePair_recovery`. -/
def futurePairGapNonnegative (T : ℝ) : Set (FutureGreenCocycle T) :=
  {p | ∀ (q : Fin 5 → ℚ) (w : ℚ),
    0 ≤ futurePairGapIntegrand T p (fun i => q i) w}

/-- The countable nonnegativity tests for `measurableSet_futurePair_recovery`
form a measurable event. -/
theorem measurableSet_futurePairGapNonnegative (T : ℝ) :
    MeasurableSet (futurePairGapNonnegative T) := by
  -- Each test is an inequality between measurable fixed-coordinate evaluations.
  rw [futurePairGapNonnegative, Set.ofPred_forall]
  apply MeasurableSet.iInter; intro q
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter; intro w
  apply measurableSet_le measurable_const
  unfold futurePairGapIntegrand
  exact ((ContinuousMap.measurable_eval _).comp measurable_fst).mul
    (((ContinuousMap.measurable_eval _).comp measurable_snd).exp)

/-- Continuity extends the nonnegativity tests of
`measurableSet_futurePair_recovery` to all real gap and spatial coordinates. -/
theorem futurePairGapNonnegative_apply (T : ℝ) (p : FutureGreenCocycle T)
    (hp : p ∈ futurePairGapNonnegative T) (a : Fin 5 → ℝ) (w : ℝ) :
    0 ≤ futurePairGapIntegrand T p a w := by
  -- Rational gap and spatial coordinates are dense in the whole parameter space.
  let f : (Fin 5 → ℚ) × ℚ → (Fin 5 → ℝ) × ℝ :=
    fun q => (fun i => q.1 i, q.2)
  have hd : DenseRange f :=
    (DenseRange.piMap (fun _ => Rat.denseRange_cast)).prodMap Rat.denseRange_cast
  let E : Set ((Fin 5 → ℝ) × ℝ) :=
    {q | 0 ≤ futurePairGapIntegrand T p q.1 q.2}
  have hc : IsClosed E := isClosed_le continuous_const (continuous_gapIntegrand T p)
  have hr : Set.range f ⊆ E := by
    rintro _ ⟨⟨q, z⟩, rfl⟩
    exact hp q z
  have he : (a, w) ∈ closure (Set.range f) := by rw [hd.closure_range]; trivial
  exact closure_minimal hr hc he

/-- The joint exact masses in `finite_start_recovery_provider`, together with
nonnegativity, imply the compact uniform event. -/
theorem futurePairGapUniform_of_integral (T : ℝ) (p : FutureGreenCocycle T)
    (hnonneg : ∀ a w, 0 ≤ futurePairGapIntegrand T p a w)
    (hmass : ∀ a, Integrable (futurePairGapIntegrand T p a) ∧
      (∫ w, futurePairGapIntegrand T p a w) = futurePairGapTarget T p a) :
    p ∈ futurePairGapUniform T := by
  apply futurePairGapUniform_of_tendsto
  · -- Larger intervals have larger integrals of a nonnegative function.
    intro a m n hmn
    apply setIntegral_mono_set (hmass a).1.integrableOn
      (Filter.Eventually.of_forall (hnonneg a))
    apply Filter.Eventually.of_forall
    intro w hw
    apply Set.Icc_subset_Icc ?_ ?_ hw
    · exact neg_le_neg (Nat.cast_le.mpr hmn)
    · exact Nat.cast_le.mpr hmn
  · -- Exhaustion of the line gives the prescribed full mass as the limit.
    intro a
    have hcover : AECover (volume : Measure ℝ) Filter.atTop
        (fun m : ℕ => Set.Icc (-(m : ℝ)) (m : ℝ)) :=
      aecover_Icc (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        tendsto_natCast_atTop_atTop
    rw [← (hmass a).2]
    exact hcover.integral_tendsto_of_countably_generated (hmass a).1

/-- The finite-start pair satisfies the measurable compact and nonnegative
events, by `finite_start_recovery_provider` and `isRnField_ae_positive`. -/
theorem finiteStart_futurePair_gap_events_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (S T lam : ℝ) (hST : S ≤ T) (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam S (U p)) :
    ∀ᵐ p ∂P.prod BM,
      let q := (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hST (U p))
      q ∈ futurePairGapUniform T ∩ futurePairGapNonnegative T := by
  -- The provider and field positivity hold simultaneously on the product space.
  filter_upwards [finite_start_recovery_provider P W hW Z hZ BM hBM S lam, hU,
    Measure.QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst (μ := P) (ν := BM))
      (GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ)] with p hp hu hz
  let q := (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hST (U p))
  have hn : ∀ a w, 0 ≤ futurePairGapIntegrand T q a w := by
    intro a w
    -- The heat kernel and normalized Green field are strictly positive.
    have ht : T + Real.exp (a 0) < T + Real.exp (a 0) + Real.exp (a 2) :=
      lt_add_of_pos_right _ (Real.exp_pos _)
    have hg : 0 ≤ GreensCDRP.greenFunction (Z p.1) 1
        (T + Real.exp (a 0)) w (T + Real.exp (a 0) + Real.exp (a 2)) (a 4) ht :=
      (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr ht) _)
        (hz _ _ _ _ 1 ht.le)).le
    simpa only [futurePairGapIntegrand, q, brownianFutureGreen, GreensCDRP.sheGreen,
      ContinuousMap.coe_mk] using mul_nonneg hg (Real.exp_pos _).le
  have hm : ∀ a, Integrable (futurePairGapIntegrand T q a) ∧
      (∫ w, futurePairGapIntegrand T q a w) = futurePairGapTarget T q a := by
    intro a
    have hr : S < T + Real.exp (a 0) := hST.trans_lt (lt_add_of_pos_right _ (Real.exp_pos _))
    have hs : S < T + Real.exp (a 1) := hST.trans_lt (lt_add_of_pos_right _ (Real.exp_pos _))
    have ht : T + Real.exp (a 0) < T + Real.exp (a 0) + Real.exp (a 2) :=
      lt_add_of_pos_right _ (Real.exp_pos _)
    have h := hp (U p) hu (T + Real.exp (a 0)) (T + Real.exp (a 1))
      (T + Real.exp (a 0) + Real.exp (a 2)) (a 3) (a 4) hr ht hs
    -- The provider's logarithmic recovery yields the exponential target.
    have he := Real.exp_log h.2.2.2.2.1
    rw [← h.2.2.2.2.2] at he
    constructor
    · change Integrable (fun w => futurePairGapIntegrand T q a w)
      simpa only [futurePairGapIntegrand, q, brownianFutureGreen, finiteStartIncrements,
        GreensCDRP.sheGreen, GreensCDRP.greenFunction, ContinuousMap.coe_mk] using h.2.2.2.1
    · simpa only [futurePairGapIntegrand, futurePairGapTarget, q, brownianFutureGreen,
        finiteStartIncrements, GreensCDRP.sheGreen, GreensCDRP.greenFunction,
        ContinuousMap.coe_mk] using he.symm
  exact ⟨futurePairGapUniform_of_integral T q hn hm, fun a w => hn _ _⟩

/-- The future-pair law transfers the joint real-coordinate recovery from
`finiteStart_futurePair_gap_events_ae`. -/
theorem futurePair_real_recovery_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (S T lam : ℝ) (hST : S ≤ T) (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam S (U p))
    {D : Set ℝ} (l : D) (ν : Measure (ExtendedSpace Ω D))
    (hlaw : ProbabilityTheory.IdentDistrib (extendedFuturePair Z T l)
      (fun p : BrownianStartSample Ω =>
        (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hST (U p))) ν (P.prod BM)) :
    ∀ᵐ p ∂ν, ∀ (r s t x y : ℝ) (hTr : T < r) (hTs : T < s) (hrt : r < t),
      let g := signedRecoveryIntegrand (Z p.1) (extendedBusemann p l) s x r t y hrt
      Integrable g ∧ 0 < ∫ w, g w ∧
        extendedBusemann p l ((s,x),(t,y)) = Real.log (∫ w, g w) ∧
        Real.exp (extendedBusemann p l ((s,x),(t,y))) = ∫ w, g w := by
  -- Transfer the measurable event supplied by the finite-start pair.
  have he := hlaw.symm.ae_snd
    ((measurableSet_futurePairGapUniform T).inter (measurableSet_futurePairGapNonnegative T))
    (finiteStart_futurePair_gap_events_ae P W hW Z hZ BM hBM S T lam hST U hU)
  filter_upwards [he] with p hp
  intro r s t x y hTr hTs hrt
  let a : Fin 5 → ℝ := ![Real.log (r - T), Real.log (s - T), Real.log (t - r), x, y]
  let q := extendedFuturePair Z T l p
  have h := futurePairGapUniform_integral T q hp.1 a
    (futurePairGapNonnegative_apply T q hp.2 a)
  change Integrable (fun w => futurePairGapIntegrand T q a w) ∧ _ at h
  -- Logarithms of the positive gaps recover the original real coordinates.
  have hrt' : T + (r - T) + (t - r) = t := by ring
  have hval : Integrable (signedRecoveryIntegrand (Z p.1) (extendedBusemann p l) s x r t y hrt) ∧
      (∫ w, signedRecoveryIntegrand (Z p.1) (extendedBusemann p l) s x r t y hrt w) =
        Real.exp (extendedBusemann p l ((s,x),(t,y))) := by
    change Integrable (fun w => signedRecoveryIntegrand (Z p.1) (extendedBusemann p l)
      s x r t y hrt w) ∧ _
    simpa [futurePairGapIntegrand, futurePairGapTarget, a, q, extendedFuturePair,
      extendedFutureRestriction, extendedBusemann, signedRecoveryIntegrand,
      brownianFutureGreen, ContinuousMap.coe_mk, Real.exp_log (sub_pos.mpr hTr),
      Real.exp_log (sub_pos.mpr hTs), Real.exp_log (sub_pos.mpr hrt), hrt'] using h
  have hpos : 0 < ∫ w, signedRecoveryIntegrand (Z p.1) (extendedBusemann p l) s x r t y hrt w := by
    rw [hval.2]
    exact Real.exp_pos _
  exact ⟨hval.1, hpos, by rw [hval.2, Real.log_exp], hval.2.symm⟩

/-- Recovery holds simultaneously at every dense slope and all ordered real
coordinates, by `futurePair_real_recovery_ae`. -/
theorem extended_dense_real_recovery_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    {D : Set ℝ} [Countable D] (U : BrownianStartFamily Ω)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (ν : Measure (ExtendedSpace Ω D))
    (hlaw : ∀ (T S : ℝ) (hST : S ≤ T) (l : D), ProbabilityTheory.IdentDistrib (extendedFuturePair Z T l)
      (fun p : BrownianStartSample Ω =>
        (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hST (U (S, l) p)))
      ν (P.prod BM)) :
    ∀ᵐ p ∂extendedProbability ν, ∀ (l : D) (r s t x y : ℝ) (hrt : r < t),
      let g := signedRecoveryIntegrand (Z p.1) (extendedBusemann p l) s x r t y hrt
      Integrable g ∧ 0 < ∫ w, g w ∧
        extendedBusemann p l ((s,x),(t,y)) = Real.log (∫ w, g w) ∧
        Real.exp (extendedBusemann p l ((s,x),(t,y))) = ∫ w, g w := by
  -- Intersect the events for countably many slopes and negative integer cuts.
  have hall : ∀ᵐ p ∂ν, ∀ (l : D) (n : ℕ),
      ∀ (r s t x y : ℝ) (hTr : -(n : ℝ) < r) (hTs : -(n : ℝ) < s) (hrt : r < t),
        let g := signedRecoveryIntegrand (Z p.1) (extendedBusemann p l) s x r t y hrt
        Integrable g ∧ 0 < ∫ w, g w ∧
          extendedBusemann p l ((s,x),(t,y)) = Real.log (∫ w, g w) ∧
          Real.exp (extendedBusemann p l ((s,x),(t,y))) = ∫ w, g w := by
    apply ae_all_iff.mpr; intro l
    apply ae_all_iff.mpr; intro n
    let T : ℝ := -(n : ℝ)
    let S : ℝ := T - 1
    have hST : S ≤ T := by dsimp [S]; linarith
    exact futurePair_real_recovery_ae P W hW Z hZ BM hBM S T l hST
      (U (S, l)) (hU S l) l ν (hlaw T S hST l)
  -- Completion preserves the almost-everywhere filter, and one cut covers r and s.
  change ∀ᵐ p ∂ν.completion, _
  rw [Measure.ae_completion]
  filter_upwards [hall] with p hp
  intro l r s t x y hrt
  obtain ⟨n, hn⟩ := exists_nat_gt (max (-r) (-s))
  have hr : -(n : ℝ) < r := by linarith [le_max_left (-r) (-s)]
  have hs : -(n : ℝ) < s := by linarith [le_max_right (-r) (-s)]
  exact hp l n r s t x y hr hs hrt

end KPZErgodicity
end
