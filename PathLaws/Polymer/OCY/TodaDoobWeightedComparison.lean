module

public import PathLaws.Polymer.OCY.TodaDoobTopDomination
public import Mathlib.Probability.Kernel.Disintegration.Integral

/-! Compact path observations for the finite-start Toda Doob comparison. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace PathLaws.Polymer.OCY

private instance exterior_locallyCompact (t a b : ℝ≥0) :
    LocallyCompactSpace ↥((Iic a ∪ Ici b) ∩ Iic t) :=
  ((isClosed_Iic.union isClosed_Ici).inter isClosed_Iic).locallyCompactSpace

/-- The full exterior observation in
`exists_smooth_whittaker_doob_interior_top_domination`: the top path outside
the window and every lower path on the full compact horizon. -/
def compactRowExterior {N : ℕ} (t a b : ℝ≥0)
    (p : Fin (N + 1) → C(Icc (0 : ℝ) (t : ℝ), ℝ)) :
    C(↥((Iic a ∪ Ici b) ∩ Iic t), ℝ) ×
      (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ)) :=
  (⟨fun v => p 0 ⟨v.1, v.1.coe_nonneg, v.2.2⟩, by fun_prop⟩,
    fun i => p i.succ)

/-- The top segment on a window contained in the compact horizon, as in
`exists_smooth_whittaker_doob_interior_top_domination`. -/
def compactRowTopSegment {N : ℕ} (t a b : ℝ≥0) (hbt : b ≤ t)
    (p : Fin (N + 1) → C(Icc (0 : ℝ) (t : ℝ), ℝ)) :
    C(Icc (a : ℝ) (b : ℝ), ℝ) :=
  ⟨fun s => p 0 ⟨s.1, a.coe_nonneg.trans s.2.1,
    s.2.2.trans (show (b : ℝ) ≤ t from hbt)⟩, by fun_prop⟩

/-- The exterior observation from
`exists_smooth_whittaker_doob_interior_top_domination` is continuous on compact
row paths. -/
theorem continuous_compactRowExterior {N : ℕ} (t a b : ℝ≥0) :
    Continuous (@compactRowExterior N t a b) := by
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (Fin (N + 1) → C(Icc (0 : ℝ) (t : ℝ), ℝ)) ×
      ↥((Iic a ∪ Ici b) ∩ Iic t) => p.1 0 ⟨p.2.1, p.2.1.coe_nonneg, p.2.2.2⟩)
    fun_prop
  · exact continuous_pi fun i => continuous_apply i.succ

/-- The top window restriction used by
`exists_smooth_whittaker_doob_interior_top_domination` is continuous. -/
theorem continuous_compactRowTopSegment {N : ℕ} (t a b : ℝ≥0) (hbt : b ≤ t) :
    Continuous (@compactRowTopSegment N t a b hbt) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Fin (N + 1) → C(Icc (0 : ℝ) (t : ℝ), ℝ)) ×
    Icc (a : ℝ) (b : ℝ) => p.1 0 ⟨p.2.1, a.coe_nonneg.trans p.2.2.1,
      p.2.2.2.trans (show (b : ℝ) ≤ t from hbt)⟩)
  fun_prop

/-- The compact observations agree with the Brownian input observations in
`exists_smooth_whittaker_doob_interior_top_domination`. -/
theorem compactRow_observations_brownianInput {N : ℕ} (t a b : ℝ≥0) (hbt : b ≤ t)
    (x : TodaState N) (w : InputPaths N) :
    compactRowExterior t a b (fun i => brownianSegment t (x i) (w i)) =
      (⟨fun v => x 0 + w 0 v.1, by fun_prop⟩,
        fun i => brownianSegment t (x i.succ) (w i.succ)) ∧
    compactRowTopSegment t a b hbt (fun i => brownianSegment t (x i) (w i)) =
      ⟨fun s => x 0 + w 0 ⟨s.1, a.coe_nonneg.trans s.2.1⟩, by fun_prop⟩ := by
  -- Both restrictions evaluate the same compact Brownian paths.
  constructor
  · apply Prod.ext
    · ext v
      rfl
    · rfl
  · ext s
    rfl

-- Integrate the full observation conditional order against a nonnegative test.
private theorem weighted_order {X A E : Type*} [MeasurableSpace X]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (Q : Measure X) [IsProbabilityMeasure Q] (O : X → A) (U : X → E)
    (hO : Measurable O) (hU : Measurable U)
    (C : Kernel A E) [IsMarkovKernel C]
    (hJ : Q.map (fun w => (O w, U w)) = (Q.map O) ⊗ₘ C)
    (g : A →ᵇ ℝ) (hg : ∀ o, 0 ≤ g o) (f : E →ᵇ ℝ)
    (B : A → ℝ) (hB : Measurable B) (hBb : ∀ o, ‖B o‖ ≤ ‖f‖)
    (horder : ∀ᵐ o ∂Q.map O, B o ≤ ∫ v, f v ∂C o) :
    Measurable (fun w => g (O w) * B (O w)) ∧
    Measurable (fun w => g (O w) * f (U w)) ∧
    Integrable (fun w => g (O w) * B (O w)) Q ∧
    Integrable (fun w => g (O w) * f (U w)) Q ∧
    (∫ w, g (O w) * B (O w) ∂Q) ≤ ∫ w, g (O w) * f (U w) ∂Q := by
  let D : A → ℝ := fun o => ∫ v, f v ∂C o
  have hD : StronglyMeasurable D := by
    have hf : StronglyMeasurable (fun p : A × E => f p.2) :=
      f.continuous.measurable.stronglyMeasurable.comp_measurable measurable_snd
    exact hf.integral_kernel_prod_right'
  have hleftm : Measurable (fun w => g (O w) * B (O w)) :=
    (g.continuous.measurable.comp hO).mul (hB.comp hO)
  have hrightm : Measurable (fun w => g (O w) * f (U w)) :=
    (g.continuous.measurable.comp hO).mul (f.continuous.measurable.comp hU)
  have hleft : Integrable (fun w => g (O w) * B (O w)) Q := by
    apply Integrable.mono' (integrable_const (‖g‖ * ‖f‖)) hleftm.aestronglyMeasurable
    filter_upwards [] with w
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm _) (hBb _) (norm_nonneg _) (norm_nonneg _)
  have hright : Integrable (fun w => g (O w) * f (U w)) Q := by
    apply Integrable.mono' (integrable_const (‖g‖ * ‖f‖)) hrightm.aestronglyMeasurable
    filter_upwards [] with w
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have hmid : Integrable (fun w => g (O w) * D (O w)) Q := by
    apply Integrable.mono' (integrable_const (‖g‖ * ‖f‖))
      ((g.continuous.measurable.comp hO).aestronglyMeasurable.mul
        (hD.comp_measurable hO).aestronglyMeasurable)
    filter_upwards [] with w
    change ‖g (O w) * D (O w)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm _) (f.norm_integral_le_norm _)
      (norm_nonneg _) (norm_nonneg _)
  -- The joint observation law turns the conditional average into the observed test.
  let G : A × E → ℝ := fun p => g p.1 * f p.2
  have hG : Measurable G := (g.continuous.measurable.comp measurable_fst).mul
    (f.continuous.measurable.comp measurable_snd)
  have hGi : Integrable G (Q.map O ⊗ₘ C) := by
    apply Integrable.mono' (integrable_const (‖g‖ * ‖f‖)) hG.aestronglyMeasurable
    filter_upwards [] with p
    change ‖g p.1 * f p.2‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have heq : (∫ w, g (O w) * D (O w) ∂Q) =
      ∫ w, g (O w) * f (U w) ∂Q := by
    calc
      _ = ∫ o, g o * D o ∂Q.map O := by
        rw [integral_map hO.aemeasurable]
        exact (g.continuous.measurable.stronglyMeasurable.mul hD).aestronglyMeasurable
      _ = ∫ o, ∫ v, G (o, v) ∂C o ∂Q.map O := by
        apply integral_congr_ae
        filter_upwards [] with o
        simp only [G, integral_const_mul, D]
      _ = ∫ z, G z ∂(Q.map O ⊗ₘ C) :=
        (Measure.integral_compProd hGi).symm
      _ = _ := by
        rw [← hJ, integral_map (hO.prodMk hU).aemeasurable
          hG.aestronglyMeasurable]
  -- Multiply the conditional inequality before integrating out the exterior.
  have hle : ∀ᵐ w ∂Q, g (O w) * B (O w) ≤ g (O w) * D (O w) := by
    filter_upwards [ae_of_ae_map hO.aemeasurable horder] with w hw
    exact mul_le_mul_of_nonneg_left hw (hg _)
  exact ⟨hleftm, hrightm, hleft, hright, (integral_mono_ae hleft hmid hle).trans_eq heq⟩

/-- The full-exterior weighted compact-path comparison follows from
`exists_smooth_whittaker_doob_interior_top_domination`. The Whittaker function
is the unique one specified by `whittaker_value`; the segment test may be signed. -/
theorem whittaker_doob_compact_weighted_comparison (N : ℕ)
    (ψ : TodaState N → ℝ) (hψ : ∀ x, whittaker_value N x (ψ x))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (x : TodaState N) (t a b : ℝ≥0) (hab : a < b) (hbt : b ≤ t) :
    let R := fun (w : InputPaths N) =>
      Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal)))) *
        ψ (fun i => x i + w i t) / ψ x
    let Q := (brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R w))
    let S := fun w : InputPaths N => fun i => brownianSegment t (x i) (w i)
    let μ := Q.map S
    let F := fun o : C(↥((Iic a ∪ Ici b) ∩ Iic t), ℝ) ×
        (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ)) =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab)
        (o.1 ⟨a, Or.inl le_rfl, hab.le.trans hbt⟩)
        (o.1 ⟨b, Or.inr le_rfl, hbt⟩) W : Measure C(Icc (a : ℝ) (b : ℝ), ℝ))
    (∀ w : InputPaths N,
      Integrable (fun u : Iic t => ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ u.1) -
          (x i.castSucc + w i.castSucc u.1))) (occupationTimeMeasure t) ∧
      IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
    (∀ w, 0 < R w) ∧ Integrable R (brownianInputLaw N W) ∧
    (∫ w, R w ∂brownianInputLaw N W) = 1 ∧
    ∃ hQ : IsProbabilityMeasure Q, letI := hQ
      IsProbabilityMeasure μ ∧
      ∀ (g : (C(↥((Iic a ∪ Ici b) ∩ Iic t), ℝ) ×
          (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ))) →ᵇ ℝ)
        (_hg : ∀ o, 0 ≤ g o) (f : C(Icc (a : ℝ) (b : ℝ), ℝ) →ᵇ ℝ)
        (_hf : Monotone f),
        (∀ p, Integrable f (F (compactRowExterior t a b p))) ∧
        Measurable (fun p => g (compactRowExterior t a b p) *
          (∫ v, f v ∂F (compactRowExterior t a b p))) ∧
        Measurable (fun p => g (compactRowExterior t a b p) *
          f (compactRowTopSegment t a b hbt p)) ∧
        Integrable (fun p => g (compactRowExterior t a b p) *
          (∫ v, f v ∂F (compactRowExterior t a b p))) μ ∧
        Integrable (fun p => g (compactRowExterior t a b p) *
          f (compactRowTopSegment t a b hbt p)) μ ∧
        (∫ p, g (compactRowExterior t a b p) *
          (∫ v, f v ∂F (compactRowExterior t a b p)) ∂μ) ≤
        ∫ p, g (compactRowExterior t a b p) *
          f (compactRowTopSegment t a b hbt p) ∂μ := by
  classical
  dsimp only
  -- Uniqueness identifies the arbitrary Whittaker witness with the accepted one.
  obtain ⟨φ, _, hφ, haccepted⟩ := exists_smooth_whittaker_doob_interior_top_domination N
  have heq : φ = ψ := funext fun y => (existsUnique_whittaker_value N y).unique (hφ y) (hψ y)
  subst φ
  obtain ⟨hcert, K, hsem, hK, hlocal⟩ := haccepted W hW
  obtain ⟨_, _, _, hQ, C₀, hC₀, hC₀a, C, hC, hCa, hY, hJ, hMJ, hcond, hmin,
    horder, htop⟩ := hlocal x t a b hab hbt
  have := hQ
  have := hC
  refine ⟨(hcert x t).1, (hcert x t).2.1, (hcert x t).2.2.1,
    (hcert x t).2.2.2, hQ, ?_, ?_⟩
  · infer_instance
  · intro g hg f hf
    let S := fun w : InputPaths N => fun i => brownianSegment t (x i) (w i)
    let O := fun w : InputPaths N => compactRowExterior t a b (S w)
    let U := fun w : InputPaths N => compactRowTopSegment t a b hbt (S w)
    let Q := (brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal
      (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal)))) * ψ (fun i => x i + w i t) / ψ x))
    let F := fun o : C(↥((Iic a ∪ Ici b) ∩ Iic t), ℝ) ×
        (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ)) =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab)
        (o.1 ⟨a, Or.inl le_rfl, hab.le.trans hbt⟩)
        (o.1 ⟨b, Or.inr le_rfl, hbt⟩) W : Measure C(Icc (a : ℝ) (b : ℝ), ℝ))
    let B := fun o => ∫ v, f v ∂F o
    have hS : Continuous S := by
      apply continuous_pi
      intro i
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun p : InputPaths N × Icc (0 : ℝ) (t : ℝ) =>
        x i + p.1 i ⟨p.2.1, p.2.2.1⟩)
      fun_prop
    have hO : Measurable O := ((continuous_compactRowExterior t a b).comp hS).measurable
    have hU : Measurable U := ((continuous_compactRowTopSegment t a b hbt).comp hS).measurable
    have hObs (w : InputPaths N) := compactRow_observations_brownianInput t a b hbt x w
    have hJ' : Q.map (fun w => (O w, U w)) = (Q.map O) ⊗ₘ C := by
      simpa only [O, U, S, (show (fun w => compactRowExterior t a b
        (fun i => brownianSegment t (x i) (w i))) = _ from funext fun w => (hObs w).1),
        (show (fun w => compactRowTopSegment t a b hbt
        (fun i => brownianSegment t (x i) (w i))) = _ from funext fun w => (hObs w).2)] using hJ
    -- Endpoint continuity supplies the measurable, bounded free-bridge expectation.
    have hB : Measurable B := by
      apply Continuous.measurable
      exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
        ((PathLaws.BrownianBridgeGibbs.continuous_brownianBridgeLaw
          (show (a : ℝ) < b from hab) W).comp
          (((continuous_eval_const _).comp continuous_fst).prodMk
            ((continuous_eval_const _).comp continuous_fst)))
    have hBb (o) : ‖B o‖ ≤ ‖f‖ := f.norm_integral_le_norm _
    have hfbound : ∃ c : ℝ, ∀ p, |f p| ≤ c :=
      ⟨‖f‖, fun p => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm p⟩
    -- Replace the conditional distribution by the accepted full-exterior kernel.
    have horder' : ∀ᵐ o ∂Q.map O, B o ≤ ∫ v, f v ∂C o := by
      have horder'' := horder
      have hcond' := hcond
      simp only [← (show (fun w => compactRowExterior t a b (S w)) = _ from
        funext fun w => (hObs w).1)] at horder'' hcond'
      filter_upwards [horder'', hcond'] with o ho hc
      have hh := (ho f f.continuous.measurable hfbound hf).2.2
      rw [hc] at hh
      exact hh
    have hw := weighted_order Q O U hO hU C hJ' g hg f B hB hBb horder'
    let L := fun p => g (compactRowExterior t a b p) * B (compactRowExterior t a b p)
    let D := fun p => g (compactRowExterior t a b p) * f (compactRowTopSegment t a b hbt p)
    have hLm : Measurable L := (g.continuous.measurable.mul hB).comp
      (continuous_compactRowExterior t a b).measurable
    have hDm : Measurable D :=
      (g.continuous.measurable.comp (continuous_compactRowExterior t a b).measurable).mul
        (f.continuous.measurable.comp (continuous_compactRowTopSegment t a b hbt).measurable)
    refine ⟨fun p => f.integrable (μ := F (compactRowExterior t a b p)), hLm, hDm, ?_, ?_, ?_⟩
    · exact (integrable_map_measure hLm.aestronglyMeasurable hS.measurable.aemeasurable).2 hw.2.2.1
    · exact (integrable_map_measure hDm.aestronglyMeasurable hS.measurable.aemeasurable).2 hw.2.2.2.1
    · rw [integral_map hS.measurable.aemeasurable hLm.aestronglyMeasurable,
        integral_map hS.measurable.aemeasurable hDm.aestronglyMeasurable]
      exact hw.2.2.2.2

/-- Coordinate paths of a compact Euclidean row path. This is the coordinate
conversion for the compact input path in `exists_smooth_whittaker_doob_path_restart`. -/
def compactEuclideanRowCoordinates {N : ℕ} (t : ℝ≥0)
    (p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))) :
    Fin (N + 1) → C(Icc (0 : ℝ) (t : ℝ), ℝ) :=
  fun i => ⟨fun s => p ⟨⟨s.1, s.2.1⟩, s.2.2⟩ i, by fun_prop⟩

/-- The coordinate conversion of the compact Euclidean row in
`exists_smooth_whittaker_doob_path_restart` is continuous. -/
theorem continuous_compactEuclideanRowCoordinates {N : ℕ} (t : ℝ≥0) :
    Continuous (@compactEuclideanRowCoordinates N t) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) ×
    Icc (0 : ℝ) (t : ℝ) => p.1 ⟨⟨p.2.1, p.2.2.1⟩, p.2.2.2⟩ i)
  fun_prop

/-- The compact Euclidean input path from
`exists_smooth_whittaker_doob_path_restart`, started at the deterministic row. -/
def compactEuclideanBrownianInput {N : ℕ} (t : ℝ≥0) (x : TodaState N)
    (w : InputPaths N) : C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) :=
  ⟨fun u => WithLp.toLp 2 (fun i => x i + w i u.1),
    (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) => ℝ)).comp
      (continuous_pi fun i => continuous_const.add ((w i).continuous.comp continuous_subtype_val))⟩

/-- The compact Euclidean Brownian input in
`exists_smooth_whittaker_doob_path_restart` is continuous in its input paths. -/
theorem continuous_compactEuclideanBrownianInput {N : ℕ} (t : ℝ≥0) (x : TodaState N) :
    Continuous (compactEuclideanBrownianInput t x) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) => ℝ)).comp
  apply continuous_pi
  intro i
  change Continuous (fun p : InputPaths N × Iic t => x i + p.1 i p.2.1)
  fun_prop

/-- The coordinates of the compact Euclidean Brownian input are the scalar
segments used in `exists_smooth_whittaker_doob_interior_top_domination`. -/
theorem compactEuclideanRowCoordinates_input {N : ℕ} (t : ℝ≥0) (x : TodaState N)
    (w : InputPaths N) :
    compactEuclideanRowCoordinates t (compactEuclideanBrownianInput t x w) =
      (fun i => brownianSegment t (x i) (w i)) := by
  -- Evaluate each coordinate at each compact time.
  ext i s
  rfl

/-- `exists_smooth_whittaker_doob_interior_top_domination`, integrated against
any nonnegative bounded continuous full-exterior weight on the literal compact
Euclidean Whittaker–Doob path. The increasing segment test may be signed. -/
theorem whittaker_doob_euclidean_compact_weighted_comparison (N : ℕ)
    (ψ : TodaState N → ℝ) (hψ : ∀ x, whittaker_value N x (ψ x))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (x : TodaState N) (t a b : ℝ≥0) (hab : a < b) (hbt : b ≤ t) :
    let R := fun (w : InputPaths N) =>
      Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal)))) *
        ψ (fun i => x i + w i t) / ψ x
    let Q := (brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R w))
    let μ := Q.map (compactEuclideanBrownianInput t x)
    let O := fun p => compactRowExterior t a b (compactEuclideanRowCoordinates t p)
    let U := fun p => compactRowTopSegment t a b hbt (compactEuclideanRowCoordinates t p)
    let F := fun o : C(↥((Iic a ∪ Ici b) ∩ Iic t), ℝ) ×
        (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ)) =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab)
        (o.1 ⟨a, Or.inl le_rfl, hab.le.trans hbt⟩)
        (o.1 ⟨b, Or.inr le_rfl, hbt⟩) W : Measure C(Icc (a : ℝ) (b : ℝ), ℝ))
    (∀ w : InputPaths N,
      Integrable (fun u : Iic t => ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ u.1) -
          (x i.castSucc + w i.castSucc u.1))) (occupationTimeMeasure t) ∧
      IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
    (∀ w, 0 < R w) ∧ Integrable R (brownianInputLaw N W) ∧
    (∫ w, R w ∂brownianInputLaw N W) = 1 ∧
    ∃ hQ : IsProbabilityMeasure Q, letI := hQ
      IsProbabilityMeasure μ ∧
      ∀ (g : (C(↥((Iic a ∪ Ici b) ∩ Iic t), ℝ) ×
          (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ))) →ᵇ ℝ)
        (_hg : ∀ o, 0 ≤ g o) (f : C(Icc (a : ℝ) (b : ℝ), ℝ) →ᵇ ℝ)
        (_hf : Monotone f),
        (∀ p, Integrable f (F (O p))) ∧
        Measurable (fun p => g (O p) * (∫ v, f v ∂F (O p))) ∧
        Measurable (fun p => g (O p) * f (U p)) ∧
        Integrable (fun p => g (O p) * (∫ v, f v ∂F (O p))) μ ∧
        Integrable (fun p => g (O p) * f (U p)) μ ∧
        (∫ p, g (O p) * (∫ v, f v ∂F (O p)) ∂μ) ≤
          ∫ p, g (O p) * f (U p) ∂μ := by
  classical
  dsimp only
  obtain ⟨hpot, hpos, hint, hnorm, hQ, _, hcomp⟩ :=
    whittaker_doob_compact_weighted_comparison N ψ hψ W hW x t a b hab hbt
  have := hQ
  refine ⟨hpot, hpos, hint, hnorm, hQ, inferInstance, ?_⟩
  intro g hg f hf
  obtain ⟨hfi, hLm, hDm, hLi, hDi, hle⟩ := hcomp g hg f hf
  let R := fun w : InputPaths N =>
    Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
      Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal)))) *
      ψ (fun i => x i + w i t) / ψ x
  let Q := (brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R w))
  let S := compactEuclideanBrownianInput t x
  let C := @compactEuclideanRowCoordinates N t
  let μ := Q.map S
  -- The compact coordinate map sends the Euclidean law to the scalar-row law.
  have hmap : μ.map C = Q.map (fun w : InputPaths N =>
      fun i => brownianSegment t (x i) (w i)) := by
    rw [Measure.map_map (continuous_compactEuclideanRowCoordinates t).measurable
      (continuous_compactEuclideanBrownianInput t x).measurable]
    congr 1
  let F := fun o : C(↥((Iic a ∪ Ici b) ∩ Iic t), ℝ) ×
      (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ)) =>
    (brownianBridgeLaw (show (a : ℝ) < b from hab)
      (o.1 ⟨a, Or.inl le_rfl, hab.le.trans hbt⟩)
      (o.1 ⟨b, Or.inr le_rfl, hbt⟩) W : Measure C(Icc (a : ℝ) (b : ℝ), ℝ))
  let L := fun p => g (compactRowExterior t a b p) *
    (∫ v, f v ∂F (compactRowExterior t a b p))
  let D := fun p => g (compactRowExterior t a b p) * f (compactRowTopSegment t a b hbt p)
  change Measurable L at hLm
  change Measurable D at hDm
  rw [← hmap] at hLi hDi hle
  -- Pull the two integrable tests and their comparison back to Euclidean paths.
  refine ⟨fun p => hfi (C p), hLm.comp (continuous_compactEuclideanRowCoordinates t).measurable,
    hDm.comp (continuous_compactEuclideanRowCoordinates t).measurable, ?_, ?_, ?_⟩
  · exact (integrable_map_measure hLm.aestronglyMeasurable
      (continuous_compactEuclideanRowCoordinates t).measurable.aemeasurable).1 hLi
  · exact (integrable_map_measure hDm.aestronglyMeasurable
      (continuous_compactEuclideanRowCoordinates t).measurable.aemeasurable).1 hDi
  · rw [integral_map (continuous_compactEuclideanRowCoordinates t).measurable.aemeasurable
        hLm.aestronglyMeasurable,
      integral_map (continuous_compactEuclideanRowCoordinates t).measurable.aemeasurable
        hDm.aestronglyMeasurable] at hle
    exact hle

end PathLaws.Polymer.OCY
