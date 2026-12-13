module

public import PathLaws.Polymer.OCY.TodaSpatialCutoffFamily
public import PathLaws.Polymer.OCY.TodaWeightedCommutatorBound
public import PathLaws.Polymer.OCY.TodaCancelledCurveMoments

@[expose] public section

/-! # Removal of spatial cutoffs in the Toda row-link comparison -/

open Set MeasureTheory ProbabilityTheory
open scoped ContDiff Topology NNReal

namespace PathLaws.Polymer.OCY
noncomputable local instance todaCutoffSecondNormed (n : ℕ) :
    NormedAddCommGroup ((TodaState (n + 1) × TodaState n) →L[ℝ]
      (TodaState (n + 1) × TodaState n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The cutoffs of `exists_toda_spatial_cutoff_family` have uniformly bounded
first and second derivatives, which vanish on their inner balls. -/
theorem exists_toda_spatial_cutoff_first_second_jets (n : ℕ) :
    ∃ (χ : ℝ → (TodaState (n + 1) × TodaState n) → ℝ) (M : ℝ),
      0 < M ∧ ∀ R, 1 ≤ R →
        ContDiff ℝ ∞ (χ R) ∧ HasCompactSupport (χ R) ∧
        (∀ z ∈ Metric.closedBall 0 R, χ R z = 1) ∧
        (∀ z, ‖fderiv ℝ (χ R) z‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ (χ R)) z‖ ≤ M) ∧
        (∀ z, ‖z‖ < R → fderiv ℝ (χ R) z = 0 ∧
          fderiv ℝ (fderiv ℝ (χ R)) z = 0) := by
  obtain ⟨χ, C, hC, hχ⟩ := exists_toda_spatial_cutoff_family n
  refine ⟨χ, C + 1, by linarith, ?_⟩
  intro R hR
  obtain ⟨hs, hc, _, hone, hb, hz⟩ := hχ R hR
  refine ⟨hs, hc, hone, ?_, ?_⟩
  · -- Translate the iterated-derivative bounds into the commutator's jets.
    intro z
    constructor
    · have h := hb 1 (by omega) z
      rw [norm_iteratedFDeriv_one] at h
      linarith
    · have h := hb 2 (by omega) z
      rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h
      linarith
  · -- The plateau makes both jet norms zero on the inner ball.
    intro z hzr
    have hball : z ∈ Metric.ball (0 : TodaState (n + 1) × TodaState n) R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hzr
    have h₁ := hz 1 (by omega) z hball
    have h₂ := hz 2 (by omega) z hball
    constructor
    · apply norm_eq_zero.mp
      have h := congrArg norm h₁
      simpa only [norm_iteratedFDeriv_one, norm_zero] using h
    · apply norm_eq_zero.mp
      have h := congrArg norm h₂
      rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, norm_zero] at h
      exact h

-- The exponential moment supplies one extra unit of decay beyond the
-- weighted commutator growth, uniformly outside the radius.
private theorem weighted_tail_bound (A B R S p c : ℝ)
    (hA : 0 ≤ A) (hp : 0 < p) (hS : R ≤ S)
    (hc : |p * c| ≤ A * Real.exp (B * S)) :
    |c| ≤ (A * Real.exp (-R)) * (Real.exp ((B + 1) * S) / p) := by
  -- Divide the weighted estimate by the positive Whittaker value.
  have hpc : p * |c| ≤ A * Real.exp (B * S) := by
    simpa only [abs_mul, abs_of_pos hp] using hc
  -- The extra exponential moment absorbs the radius decay.
  have he : Real.exp (B * S) ≤ Real.exp (-R) * Real.exp ((B + 1) * S) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have h := hpc.trans (mul_le_mul_of_nonneg_left he hA)
  have h' : p * |c| ≤ p * ((A * Real.exp (-R)) *
      (Real.exp ((B + 1) * S) / p)) := by
    calc
      p * |c| ≤ A * (Real.exp (-R) * Real.exp ((B + 1) * S)) := h
      _ = p * ((A * Real.exp (-R)) * (Real.exp ((B + 1) * S) / p)) := by
        field_simp
  exact le_of_mul_le_mul_left h' hp

-- Integrate the pointwise estimate against either composed measure.
private theorem weighted_tail_integral_bound {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) (S p c : E → ℝ) (A B R M : ℝ)
    (hA : 0 ≤ A) (hp : ∀ z, 0 < p z)
    (hc : MeasureTheory.Integrable c μ)
    (hm : MeasureTheory.Integrable (fun z => Real.exp ((B + 1) * S z) / p z) μ)
    (hM : (∫ z, Real.exp ((B + 1) * S z) / p z ∂μ) ≤ M)
    (hzero : ∀ z, S z < R → c z = 0)
    (hbound : ∀ z, R ≤ S z → |p z * c z| ≤ A * Real.exp (B * S z)) :
    |∫ z, c z ∂μ| ≤ (A * Real.exp (-R)) * M := by
  -- Split the plateau and exterior estimates before integrating.
  have hpoint (z : E) : |c z| ≤ (A * Real.exp (-R)) *
      (Real.exp ((B + 1) * S z) / p z) := by
    by_cases hz : S z < R
    · rw [hzero z hz, abs_zero]
      have := hp z
      positivity
    · exact weighted_tail_bound A B R (S z) (p z) (c z) hA (hp z)
        (le_of_not_gt hz) (hbound z (le_of_not_gt hz))
  calc
    |∫ z, c z ∂μ| ≤ ∫ z, |c z| ∂μ := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ z, (A * Real.exp (-R)) * (Real.exp ((B + 1) * S z) / p z) ∂μ :=
      MeasureTheory.integral_mono_ae hc.abs (hm.const_mul _) (Filter.Eventually.of_forall hpoint)
    _ = (A * Real.exp (-R)) * (∫ z, Real.exp ((B + 1) * S z) / p z ∂μ) :=
      MeasureTheory.integral_const_mul _ _
    _ ≤ (A * Real.exp (-R)) * M := mul_le_mul_of_nonneg_left hM (by positivity)

-- The cutoff identity supplies interval integrability on the whole strip.
private theorem strip_integral_bound (T D : ℝ) (hT : 0 ≤ T) (F : ℝ → ℝ)
    (hF : IntervalIntegrable F MeasureTheory.volume 0 T)
    (hbound : ∀ t ∈ Set.Icc 0 T, |F t| ≤ D) :
    |∫ t in (0 : ℝ)..T, F t| ≤ T * D := by
  -- Integrate the uniform bound over the finite interval.
  calc
    |∫ t in (0 : ℝ)..T, F t| ≤ ∫ t in (0 : ℝ)..T, |F t| :=
      intervalIntegral.abs_integral_le_integral_abs hT
    _ ≤ ∫ _ in (0 : ℝ)..T, D :=
      intervalIntegral.integral_mono_on hT hF.abs intervalIntegrable_const hbound
    _ = T * D := by simp

-- A radius-independent difference bounded by a decaying tail must vanish.
private theorem eq_zero_of_exp_tail (d C R₀ : ℝ)
    (h : ∀ R ≥ R₀, |d| ≤ C * Real.exp (-R)) : d = 0 := by
  -- The exponential factor tends to zero as the cutoff expands.
  have ht : Filter.Tendsto (fun R : ℝ => C * Real.exp (-R)) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using Filter.Tendsto.const_mul C Real.tendsto_exp_neg_atTop_nhds_zero
  have hb : |d| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht (Filter.eventually_atTop.mpr ⟨R₀, h⟩)
  exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg d))

-- Apply the interval estimates to the two terms of the cutoff identity.
private theorem cutoff_identity_limit (d T A M R₀ : ℝ) (hT : 0 ≤ T)
    (F G : ℝ → ℝ → ℝ)
    (hint : ∀ R ≥ R₀, IntervalIntegrable (F R) MeasureTheory.volume 0 T ∧
      IntervalIntegrable (G R) MeasureTheory.volume 0 T)
    (hbound : ∀ R ≥ R₀, ∀ t ∈ Set.Icc 0 T,
      |F R t| ≤ (A * Real.exp (-R)) * M ∧
      |G R t| ≤ (A * Real.exp (-R)) * M)
    (hid : ∀ R ≥ R₀, d = (∫ t in (0 : ℝ)..T, F R t) -
      (∫ t in (0 : ℝ)..T, G R t)) : d = 0 := by
  -- Bound both time integrals and send their common radius to infinity.
  apply eq_zero_of_exp_tail d (2 * T * A * M) R₀
  intro R hR
  have hF := strip_integral_bound T ((A * Real.exp (-R)) * M) hT (F R)
    (hint R hR).1 (fun t ht => (hbound R hR t ht).1)
  have hG := strip_integral_bound T ((A * Real.exp (-R)) * M) hT (G R)
    (hint R hR).2 (fun t ht => (hbound R hR t ht).2)
  rw [hid R hR]
  calc
    |(∫ t in (0 : ℝ)..T, F R t) - (∫ t in (0 : ℝ)..T, G R t)| ≤
        |∫ t in (0 : ℝ)..T, F R t| + |∫ t in (0 : ℝ)..T, G R t| := abs_sub _ _
    _ ≤ T * ((A * Real.exp (-R)) * M) + T * ((A * Real.exp (-R)) * M) :=
      add_le_add hF hG
    _ = (2 * T * A * M) * Real.exp (-R) := by ring

/-- The cutoff-free smooth-test comparison used to establish the intertwining for
O'Connell, Proposition 8.1, gives identical test integrals for the two row-link laws. -/
theorem exists_toda_row_link_backward_identity (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let P := Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW)
    let U := TodaState (n + 1)
    let V := TodaState n
    ∃ ψU : U → ℝ, ContDiff ℝ ∞ ψU ∧ (∀ x, whittaker_value (n + 1) x (ψU x)) ∧
      ∃ K : ℝ≥0 → Kernel U U, is_conservative_transition_semigroup (n + 1) K ∧
        (∀ (t : ℝ≥0) (x : U),
        (∀ w : InputPaths (n + 1), IntervalIntegrable (fun s : ℝ =>
          ∑ i : Fin (n + 1), Real.exp ((x i.succ + w i.succ s.toNNReal) -
            (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
        K t x =
      Measure.map (fun w : InputPaths (n + 1) => fun i => x i + w i t)
        ((brownianInputLaw (n + 1) W).withDensity (fun w => ENNReal.ofReal
          (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψU (fun i => x i + w i t) / ψU x)))) ∧
      ∃ Λ : Kernel U (U × V), IsMarkovKernel Λ ∧
      (∀ x, Λ x = ((volume : Measure V).withDensity (fun y => ENNReal.ofReal
        (Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψ y / ψU x))).map
            (fun y => (x, y))) ∧
      ∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ (T : ℝ≥0), 0 < (T : ℝ) → ∀ x : U,
          Integrable f ((Kernel.comp (P T) Λ) x) ∧
          Integrable f ((Kernel.comp Λ (K T)) x) ∧
          (∫ z, f z ∂((Kernel.comp (P T) Λ) x)) =
            ∫ z, f z ∂((Kernel.comp Λ (K T)) x) := by
  classical
  intro ψ P U V
  -- Uniqueness of the upper Whittaker value matches the two constructions.
  obtain ⟨ψU, hs, hU, K, hsem, hK, Λ, hΛ, hlink, hcut⟩ :=
    exists_toda_row_link_backward_cutoff_identity n W hW
  obtain ⟨φU, K', Λ', hφ, _, _, _, hlink', hK', hmom⟩ :=
    exists_toda_two_curve_cancelled_exp_moments n W hW
  have hψ : ψU = φU := funext fun x => (existsUnique_whittaker_value (n + 1) x).unique (hU x) (hφ x)
  -- The identical formulas then identify both kernels pointwise.
  have hK_eq : K = K' := by
    funext t
    ext x
    rw [(hK t x).2, hK' t x, hψ]
  have hΛ_eq : Λ = Λ' := by
    ext x
    rw [hlink x, hlink' x, hψ]
  subst K'
  subst Λ'
  refine ⟨ψU, hs, hU, K, hsem, hK, Λ, hΛ, hlink, ?_⟩
  intro f hf hfc T hT x
  -- Choose one cutoff family and a radius containing the test support.
  obtain ⟨χ, D, hD, hχ⟩ := exists_toda_spatial_cutoff_first_second_jets n
  obtain ⟨r, hr⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : U × V)
  let R₀ := max 1 r
  have hχone (R : ℝ) (hR : R₀ ≤ R) : ∀ z ∈ tsupport f, χ R z = 1 := by
    intro z hz
    apply (hχ R (le_trans (le_max_left _ _) hR)).2.2.1
    have hz' := hr hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz' ⊢
    exact le_trans hz' (le_trans (le_max_right _ _) hR)
  -- A fixed weighted commutator bound applies to all radii and times.
  obtain ⟨A, B, hA, hB, hcomm⟩ :=
    toda_row_link_weighted_backward_cutoff_commutator_bound n W hW f hf hfc D hD
  obtain ⟨M, _, hmom⟩ := hmom T x (B + 1) (by linarith)
  let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
  let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
  let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
  let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
  let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
  let G := fun (g : U × V → ℝ) (p : U × V) =>
    (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ g q (X j)) p (X j)) +
      ∑ i, fderiv ℝ (fun q => fderiv ℝ g q (Y i)) p (Y i)) +
    (∑ i, fderiv ℝ (fun q => fderiv ℝ g q (X i.castSucc)) p (Y i)) +
    (∑ j, d p j * fderiv ℝ g p (X j)) +
    ∑ i, γ p.2 i * (fderiv ℝ g p (Y i) + fderiv ℝ g p (X i.castSucc))
  let u := fun (s : ℝ) (z : U × V) => ∫ y, f y ∂P ((T : ℝ) - s).toNNReal z
  let C := fun R s z => u s z * G (χ R) z +
    (∑ j, fderiv ℝ (χ R) z (X j) * fderiv ℝ (u s) z (X j)) +
    (∑ i, fderiv ℝ (χ R) z (Y i) * fderiv ℝ (u s) z (Y i)) +
    ∑ i, (fderiv ℝ (χ R) z (X i.castSucc) * fderiv ℝ (u s) z (Y i) +
      fderiv ℝ (χ R) z (Y i) * fderiv ℝ (u s) z (X i.castSucc))
  let μ := fun t => (Kernel.comp (P t) Λ) x
  let ν := fun t => (Kernel.comp Λ (K t)) x
  have hc (R : ℝ) (hR : R₀ ≤ R) :=
    hcut f (χ R) hf hfc (hχ R (le_trans (le_max_left _ _) hR)).1
      (hχ R (le_trans (le_max_left _ _) hR)).2.1 (hχone R hR) T hT x
  have hbase := hc R₀ le_rfl
  refine ⟨hbase.2.1.1, hbase.2.2.1.1, ?_⟩
  -- Apply the strip estimate to the two commutator integrals.
  apply sub_eq_zero.mp
  apply cutoff_identity_limit _ T A M R₀ T.coe_nonneg
    (fun R t => ∫ z, C R t z ∂μ t.toNNReal)
    (fun R t => ∫ z, C R t z ∂ν t.toNNReal)
  · intro R hR
    exact ⟨(hc R hR).2.1.2.2, (hc R hR).2.2.1.2.2⟩
  · intro R hR t ht
    have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
    have ht' : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
    -- The cancelled moment controls both laws uniformly on the strip.
    have hmoment := hmom t.toNNReal ht'
    have hpsi (z : U × V) : 0 < ψ z.2 :=
      ((Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)).2.1 z.2).2.1
    have hest (z : U × V) :=
      hcomm R (χ R) (hχ R hR1).1 (hχ R hR1).2.2.2.1
        (hχ R hR1).2.2.2.2 T t ht z
    let S := fun z : U × V => ‖z.1‖ + ‖z.2‖
    -- The product norm is bounded by the sum of the two row norms.
    have hnorm (z : U × V) : ‖z‖ ≤ S z := by
      dsimp only [S]
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    have hzero (z : U × V) (hz : S z < R) : C R t z = 0 :=
      (hest z).2.1 (lt_of_le_of_lt (hnorm z) hz)
    have hweighted (z : U × V) :
        |ψ z.2 * C R t z| ≤ A * Real.exp (B * S z) := by
      by_cases hz : ‖z‖ < R
      · have hc0 : C R t z = 0 := (hest z).2.1 hz
        rw [hc0, mul_zero, abs_zero]
        positivity
      · exact (hest z).2.2 (le_of_not_gt hz)
    -- Integrate the weighted commutator estimate on each curve.
    constructor
    · exact weighted_tail_integral_bound (μ t.toNNReal) S (fun z => ψ z.2) (C R t)
        A B R M hA hpsi ((hc R hR).2.1.2.1 t ht) hmoment.1 hmoment.2.1 hzero
        (fun z _ => hweighted z)
    · exact weighted_tail_integral_bound (ν t.toNNReal) S (fun z => ψ z.2) (C R t)
        A B R M hA hpsi ((hc R hR).2.2.1.2.1 t ht) hmoment.2.2.1 hmoment.2.2.2 hzero
        (fun z _ => hweighted z)
  · intro R hR
    exact (hc R hR).2.2.2

end PathLaws.Polymer.OCY
