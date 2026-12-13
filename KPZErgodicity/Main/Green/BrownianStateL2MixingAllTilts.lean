module

public import KPZErgodicity.Main.Green.BoundedStateCylinders
public import KPZErgodicity.Main.Green.BrownianStateInvariance
public import KPZErgodicity.Main.Green.CoupledTransitionL2
public import KPZErgodicity.AppendixC.ExtensionMarkovSemigroup
public import KPZErgodicity.Main.Green.BrownianRealTiltCoupling
public import KPZErgodicity.Main.Green.BrownianCouplingLawTransfer

/-! Shared-driver estimates for the Brownian state law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology ErgodicTheory
open scoped ENNReal NNReal

namespace KPZErgodicity

/-- `bounded_state_cylinders_dense`: a cylinder's actual shared-driver gap is
bounded by the sum of its rational-coordinate gaps. -/
theorem brownian_cylinder_shared_driver_pointwise
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (F : C(AppendixCExtension.StateCube, ℝ)) (s : Finset ℚ) (K : ℝ)
    (hLip : ∀ f g : AppendixCExtension.State,
      |F (AppendixCExtension.boundedStateCoordinates f) -
        F (AppendixCExtension.boundedStateCoordinates g)| ≤
      K * ∑ q ∈ s, |(AppendixCExtension.boundedStateCoordinates f q : ℝ) -
        (AppendixCExtension.boundedStateCoordinates g q : ℝ)|)
    (t : ℝ≥0) (ω : AppendixCExtension.Sample M)
    (f g : AppendixCExtension.State) :
    |F (AppendixCExtension.boundedStateCoordinates
      (AppendixCExtension.sols M 0 ⟨(t : ℝ), t.2⟩ ω f)) -
      F (AppendixCExtension.boundedStateCoordinates
      (AppendixCExtension.sols M 0 ⟨(t : ℝ), t.2⟩ ω g))| ≤
    K * ∑ q ∈ s, |(AppendixCExtension.boundedStateCoordinates
      (AppendixCExtension.sols M 0 ⟨(t : ℝ), t.2⟩ ω f) q : ℝ) -
      (AppendixCExtension.boundedStateCoordinates
      (AppendixCExtension.sols M 0 ⟨(t : ℝ), t.2⟩ ω g) q : ℝ)| := by
  -- Apply the cylinder estimate to the two evolutions driven by the same sample.
  exact hLip _ _

/-- `brownian_shared_noise_coupling_law_transfer`: reciprocal positive ratios
produce complementary bounded readouts. -/
theorem bounded_ratio_reciprocal (r : ℝ) (hr : 0 < r) :
    (1 / r) / (1 + 1 / r) = 1 - r / (1 + r) := by
  -- Clear the positive denominators and simplify the resulting identity.
  have h₁ : r ≠ 0 := ne_of_gt hr
  have h₂ : 1 + r ≠ 0 := ne_of_gt (by linarith)
  have h₃ : 1 + 1 / r ≠ 0 := ne_of_gt (by positivity)
  field_simp; ring


private theorem cylinder_gap_integrable {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (A B : X → AppendixCExtension.State)
    (hA : Measurable A) (hB : Measurable B) (q : ℚ) :
    Integrable (fun z => |(AppendixCExtension.boundedStateCoordinates (A z) q : ℝ) -
      (AppendixCExtension.boundedStateCoordinates (B z) q : ℝ)|) ν := by
  -- The coordinate maps are measurable and their values lie in the unit interval.
  let c : AppendixCExtension.State → ℝ := fun f => AppendixCExtension.boundedStateCoordinates f q
  have hc : Measurable c := measurable_subtype_coe.comp
    ((measurable_pi_apply q).comp AppendixCExtension.continuous_boundedStateCoordinates.measurable)
  have hb (f : AppendixCExtension.State) : ‖c f‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (AppendixCExtension.boundedStateCoordinates f q).2.1]
    exact (AppendixCExtension.boundedStateCoordinates f q).2.2
  have hgap : Measurable (fun z => |c (A z) - c (B z)|) :=
    ((hc.comp hA).sub (hc.comp hB)).abs
  -- The triangle inequality bounds the measurable gap by two.
  have hbound (z : X) : ‖|c (A z) - c (B z)|‖ ≤ 2 := by
    calc
      ‖|c (A z) - c (B z)|‖ = ‖c (A z) - c (B z)‖ := by
        simp only [Real.norm_eq_abs, abs_abs]
      _ ≤ ‖c (A z)‖ + ‖c (B z)‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith only [hb (A z), hb (B z)]
  have hLp : MemLp (fun z => |c (A z) - c (B z)|) 2 ν :=
    MemLp.of_bound hgap.aestronglyMeasurable 2 (ae_of_all _ hbound)
  exact hLp.integrable (by norm_num)

private theorem cylinder_test_gap_integrable {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (A B : X → AppendixCExtension.State)
    (hA : Measurable A) (hB : Measurable B) (F : C(AppendixCExtension.StateCube, ℝ)) :
    Integrable (fun z => |F (AppendixCExtension.boundedStateCoordinates (A z)) -
      F (AppendixCExtension.boundedStateCoordinates (B z))|) ν := by
  -- Compactness bounds the cylinder test uniformly under both readouts.
  let f : AppendixCExtension.State → ℝ := fun x => F (AppendixCExtension.boundedStateCoordinates x)
  have hf : Measurable f := F.continuous.measurable.comp
    AppendixCExtension.continuous_boundedStateCoordinates.measurable
  have hb (x : AppendixCExtension.State) : ‖f x‖ ≤ ‖F‖ := F.norm_coe_le_norm _
  have h1 : MemLp (fun z => f (A z)) 2 ν :=
    MemLp.of_bound (hf.comp hA).aestronglyMeasurable ‖F‖ (ae_of_all _ fun z => hb (A z))
  have h2 : MemLp (fun z => f (B z)) 2 ν :=
    MemLp.of_bound (hf.comp hB).aestronglyMeasurable ‖F‖ (ae_of_all _ fun z => hb (B z))
  exact ((h1.sub h2).integrable (by norm_num)).abs


private theorem cylinder_integral_bound {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (A B : X → AppendixCExtension.State)
    (hA : Measurable A) (hB : Measurable B)
    (F : C(AppendixCExtension.StateCube, ℝ)) (s : Finset ℚ) (K : ℝ)
    (hLip : ∀ f g : AppendixCExtension.State,
      |F (AppendixCExtension.boundedStateCoordinates f) -
        F (AppendixCExtension.boundedStateCoordinates g)| ≤
      K * ∑ q ∈ s, |(AppendixCExtension.boundedStateCoordinates f q : ℝ) -
        (AppendixCExtension.boundedStateCoordinates g q : ℝ)|) :
    let D := fun (q : ℚ) z => |(AppendixCExtension.boundedStateCoordinates (A z) q : ℝ) -
      (AppendixCExtension.boundedStateCoordinates (B z) q : ℝ)|
    let G := fun z => |F (AppendixCExtension.boundedStateCoordinates (A z)) -
      F (AppendixCExtension.boundedStateCoordinates (B z))|
    (∀ q, Integrable (D q) ν) ∧ Integrable G ν ∧
      (∫ z, G z ∂ν) ≤ K * ∑ q ∈ s, ∫ z, D q z ∂ν := by
  classical
  -- Boundedness gives integrability for each coordinate and the cylinder.
  have hD := cylinder_gap_integrable ν A B hA hB
  have hG := cylinder_test_gap_integrable ν A B hA hB F
  refine ⟨hD, hG, ?_⟩
  -- Integrate the Lipschitz estimate and interchange its finite sum.
  have hs := (integrable_finsetSum s (fun q _ => hD q)).const_mul K
  have hb := integral_mono_ae hG hs (ae_of_all ν fun z => hLip (A z) (B z))
  rw [integral_const_mul, integral_finsetSum s (fun q _ => hD q)] at hb
  exact hb

/-- `bounded_state_cylinders_dense`: the actual Brownian shared-driver test gap
is bounded in expectation by its finite sum of coordinate gaps. -/
theorem brownian_cylinder_shared_driver_integral_bound_all_tilts
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) BM) (lam : ℝ)
    (F : C(AppendixCExtension.StateCube, ℝ)) (s : Finset ℚ) (K : ℝ)
    (hLip : ∀ f g : AppendixCExtension.State,
      |F (AppendixCExtension.boundedStateCoordinates f) -
        F (AppendixCExtension.boundedStateCoordinates g)| ≤
      K * ∑ q ∈ s, |(AppendixCExtension.boundedStateCoordinates f q : ℝ) -
        (AppendixCExtension.boundedStateCoordinates g q : ℝ)|)
    (t : ℝ≥0) :
    let μ := brownianStateLaw BM lam
    let ν := (AppendixCExtension.sampleProbability M).prod (μ.prod μ)
    let A := fun (z : AppendixCExtension.Sample M ×
        (AppendixCExtension.State × AppendixCExtension.State)) =>
      AppendixCExtension.sols M 0 ⟨(t : ℝ), t.2⟩ z.1 z.2.1
    let B := fun (z : AppendixCExtension.Sample M ×
        (AppendixCExtension.State × AppendixCExtension.State)) =>
      AppendixCExtension.sols M 0 ⟨(t : ℝ), t.2⟩ z.1 z.2.2
    (∀ q : ℚ, Integrable (fun z =>
      |(AppendixCExtension.boundedStateCoordinates (A z) q : ℝ) -
        (AppendixCExtension.boundedStateCoordinates (B z) q : ℝ)|) ν) ∧
    Integrable (fun z => |F (AppendixCExtension.boundedStateCoordinates (A z)) -
      F (AppendixCExtension.boundedStateCoordinates (B z))|) ν ∧
    (∫ z, |F (AppendixCExtension.boundedStateCoordinates (A z)) -
      F (AppendixCExtension.boundedStateCoordinates (B z))| ∂ν) ≤
    K * ∑ q ∈ s, ∫ z,
      |(AppendixCExtension.boundedStateCoordinates (A z) q : ℝ) -
        (AppendixCExtension.boundedStateCoordinates (B z) q : ℝ)| ∂ν := by
  let : IsProbabilityMeasure (brownianStateLaw BM lam) :=
    (brownian_state_law_invariant M BM hBM lam).2.2.1
  let := (AppendixCExtension.sample_probability_provider M).2.1
  -- The two projections use the same measurable evolution sample.
  have hm := ((AppendixCExtension.readouts_measurable_provider M).1 0).2 ⟨(t : ℝ), t.2⟩
  exact cylinder_integral_bound _ _ _
    (hm.comp (measurable_fst.prodMk measurable_snd.fst))
    (hm.comp (measurable_fst.prodMk measurable_snd.snd)) F s K hLip


private theorem state_ratio_gap_nonnegative (f g : AppendixCExtension.State) (q : ℚ) :
    |(f.1.1 q / f.1.1 0) / (1 + f.1.1 q / f.1.1 0) -
      (g.1.1 q / g.1.1 0) / (1 + g.1.1 q / g.1.1 0)| =
    |(AppendixCExtension.boundedStateCoordinates f q : ℝ) -
      (AppendixCExtension.boundedStateCoordinates g q : ℝ)| := by
  -- Both states are normalized to one at the origin.
  simp only [f.2, g.2, div_one, AppendixCExtension.boundedStateCoordinates]

private theorem state_ratio_gap_negative (f g : AppendixCExtension.State) (q : ℚ) :
    |(f.1.1 0 / f.1.1 q) / (1 + f.1.1 0 / f.1.1 q) -
      (g.1.1 0 / g.1.1 q) / (1 + g.1.1 0 / g.1.1 q)| =
    |(AppendixCExtension.boundedStateCoordinates f q : ℝ) -
      (AppendixCExtension.boundedStateCoordinates g q : ℝ)| := by
  -- Normalization produces reciprocals of positive values; complements swap the gap.
  rw [f.2, g.2, bounded_ratio_reciprocal _ (f.1.2.2.1 _),
    bounded_ratio_reciprocal _ (g.1.2.2.1 _)]
  have he : (1 - f.1.1 q / (1 + f.1.1 q)) - (1 - g.1.1 q / (1 + g.1.1 q)) =
      g.1.1 q / (1 + g.1.1 q) - f.1.1 q / (1 + f.1.1 q) := by ring
  rw [he, abs_sub_comm]
  rfl


/-- `exists_brownian_shared_noise_real_tilt_ratio_coupling` and
`brownian_shared_noise_coupling_law_transfer`: the literal evolved Brownian
states have vanishing bounded-coordinate gaps along one common sequence. -/
theorem brownian_shared_driver_coordinate_tendsto_all_tilts
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) BM) (lam : ℝ) :
    ∃ (u : ℕ → ℕ), StrictMono u ∧
    let μ := (AppendixCExtension.sampleProbability M).prod
      ((brownianStateLaw BM lam).prod (brownianStateLaw BM lam))
    let gap := fun (k : ℕ) (q : ℚ)
        (z : AppendixCExtension.Sample M × (AppendixCExtension.State × AppendixCExtension.State)) =>
      |(AppendixCExtension.boundedStateCoordinates
          (AppendixCExtension.sols M 0 ⟨(u k : ℝ), Nat.cast_nonneg _⟩ z.1 z.2.1) q : ℝ) -
       (AppendixCExtension.boundedStateCoordinates
          (AppendixCExtension.sols M 0 ⟨(u k : ℝ), Nat.cast_nonneg _⟩ z.1 z.2.2) q : ℝ)|
    ∀ q : ℚ,
      (∀ k, Integrable (gap k q) μ) ∧
      Tendsto (fun k => ∫ z, gap k q z ∂μ) atTop (𝓝 0) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (brownianStateLaw BM lam) :=
    (brownian_state_law_invariant M BM hBM lam).2.2.1
  let := (AppendixCExtension.sample_probability_provider M).2.1
  have hBM' : PathLaws.is_two_sided_brownian_with_drift (fun b : C(ℝ, ℝ) => b) BM 1 0 :=
    (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM _).mp hBM
  -- Keep the same physical sequence for all ordered rational pairs.
  obtain ⟨V, u, hu, _, hV, hmono, hcouple⟩ :=
    exists_brownian_shared_noise_real_tilt_ratio_coupling ι U R P W hW hrecall Z hZ BM hBM'
  refine ⟨u, hmono, ?_⟩
  intro μ gap q
  constructor
  · intro k
    -- The established cylinder estimate includes coordinate integrability.
    have hLip : ∀ f g : AppendixCExtension.State,
        |(0 : C(AppendixCExtension.StateCube, ℝ)) (AppendixCExtension.boundedStateCoordinates f) -
          (0 : C(AppendixCExtension.StateCube, ℝ)) (AppendixCExtension.boundedStateCoordinates g)| ≤
        (0 : ℝ) * ∑ q ∈ (∅ : Finset ℚ),
          |(AppendixCExtension.boundedStateCoordinates f q : ℝ) -
            (AppendixCExtension.boundedStateCoordinates g q : ℝ)| := by
      intro f g
      simp only [ContinuousMap.zero_apply, sub_self, abs_zero, zero_mul, le_refl]
    exact (brownian_cylinder_shared_driver_integral_bound_all_tilts M BM hBM lam 0 ∅ 0 hLip
      ⟨u k, Nat.cast_nonneg _⟩).1 q
  ·
    let ν := (AppendixCExtension.sampleProbability M).prod
      ((brownianStateLaw BM lam).prod (brownianStateLaw BM lam))
    let σ := P.1.prod (BM.prod BM)
    let A := fun (k : ℕ) (z : AppendixCExtension.Sample M ×
        (AppendixCExtension.State × AppendixCExtension.State)) (f : AppendixCExtension.State) =>
      AppendixCExtension.sols M 0 ⟨(u k : ℝ), Nat.cast_nonneg _⟩ z.1 f
    let G := fun k z => |(AppendixCExtension.boundedStateCoordinates (A k z z.2.1) q : ℝ) -
      (AppendixCExtension.boundedStateCoordinates (A k z z.2.2) q : ℝ)|
    change Tendsto (fun k => ∫ z, G k z ∂ν) atTop (𝓝 0)
    let φ : ℝ × ℝ → ℝ := fun p => |p.1 / (1 + p.1) - p.2 / (1 + p.2)|
    have hφ : Measurable φ := by
      dsimp only [φ]
      fun_prop
    by_cases hq : 0 ≤ q
    · -- For nonnegative q the physical ratio has its denominator at zero.
      have hc := (hcouple lam 0 q hq).2
      apply hc.congr'
      apply Filter.Eventually.of_forall
      intro k
      have huk : (0 : ℝ) < u k := by exact_mod_cast hu k
      have hlaw := brownian_shared_noise_coupling_law_transfer P.1 W hW Z hZ M BM hBM
        V (u k : ℝ) huk lam 0 q (hV (-(u k : ℝ)) lam)
      have hi := (hlaw.comp hφ).integral_eq
      have he : (fun z => φ
          (((A k z z.2.1).1.1 q / (A k z z.2.1).1.1 0),
           ((A k z z.2.2).1.1 q / (A k z z.2.2).1.1 0))) = G k := by
        funext z
        exact state_ratio_gap_nonnegative _ _ q
      change (∫ z, _ ∂σ) = (∫ z, (fun z => φ
          (((A k z z.2.1).1.1 q / (A k z z.2.1).1.1 0),
           ((A k z z.2.2).1.1 q / (A k z z.2.2).1.1 0))) z ∂ν) at hi
      rw [he] at hi
      simpa only [Function.comp_apply, φ, Rat.cast_zero] using hi
    · -- For negative q reverse the endpoints and take the reciprocal complement.
      have hq' : q ≤ 0 := le_of_lt (lt_of_not_ge hq)
      have hc := (hcouple lam q 0 hq').2
      apply hc.congr'
      apply Filter.Eventually.of_forall
      intro k
      have huk : (0 : ℝ) < u k := by exact_mod_cast hu k
      have hlaw := brownian_shared_noise_coupling_law_transfer P.1 W hW Z hZ M BM hBM
        V (u k : ℝ) huk lam q 0 (hV (-(u k : ℝ)) lam)
      have hi := (hlaw.comp hφ).integral_eq
      have he : (fun z => φ
          (((A k z z.2.1).1.1 0 / (A k z z.2.1).1.1 q),
           ((A k z z.2.2).1.1 0 / (A k z z.2.2).1.1 q))) = G k := by
        funext z
        exact state_ratio_gap_negative _ _ q
      change (∫ z, _ ∂σ) = (∫ z, (fun z => φ
          (((A k z z.2.1).1.1 0 / (A k z z.2.1).1.1 q),
           ((A k z z.2.2).1.1 0 / (A k z z.2.2).1.1 q))) z ∂ν) at hi
      rw [he] at hi
      simpa only [Function.comp_apply, φ, Rat.cast_zero] using hi


/-- `brownian_shared_driver_coordinate_tendsto_all_tilts` and
`brownian_cylinder_shared_driver_integral_bound_all_tilts`: all bounded coordinate
cylinders have vanishing shared-driver gaps along one common sequence. -/
theorem brownian_shared_driver_cylinder_tendsto_all_tilts
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) BM) (lam : ℝ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      let ν := (AppendixCExtension.sampleProbability M).prod
        ((brownianStateLaw BM lam).prod (brownianStateLaw BM lam))
      ∀ (F : C(AppendixCExtension.StateCube, ℝ)) (s : Finset ℚ) (K : ℝ), 0 ≤ K →
      (∀ f g : AppendixCExtension.State,
        |F (AppendixCExtension.boundedStateCoordinates f) -
          F (AppendixCExtension.boundedStateCoordinates g)| ≤
        K * ∑ q ∈ s, |(AppendixCExtension.boundedStateCoordinates f q : ℝ) -
          (AppendixCExtension.boundedStateCoordinates g q : ℝ)|) →
      (∀ k, Integrable (fun z : AppendixCExtension.Sample M ×
          (AppendixCExtension.State × AppendixCExtension.State) =>
        |F (AppendixCExtension.boundedStateCoordinates
          (AppendixCExtension.sols M 0 ⟨(u k : ℝ), Nat.cast_nonneg _⟩ z.1 z.2.1)) -
         F (AppendixCExtension.boundedStateCoordinates
          (AppendixCExtension.sols M 0 ⟨(u k : ℝ), Nat.cast_nonneg _⟩ z.1 z.2.2))|) ν) ∧
      Tendsto (fun k => ∫ z : AppendixCExtension.Sample M ×
          (AppendixCExtension.State × AppendixCExtension.State),
        |F (AppendixCExtension.boundedStateCoordinates
          (AppendixCExtension.sols M 0 ⟨(u k : ℝ), Nat.cast_nonneg _⟩ z.1 z.2.1)) -
         F (AppendixCExtension.boundedStateCoordinates
          (AppendixCExtension.sols M 0 ⟨(u k : ℝ), Nat.cast_nonneg _⟩ z.1 z.2.2))|
      ∂ν) atTop (𝓝 0) := by
  classical
  -- The coordinate coupling supplies a single sequence for every test.
  obtain ⟨u, hu, hcoord⟩ :=
    brownian_shared_driver_coordinate_tendsto_all_tilts M ι U R P W hW hrecall Z hZ BM hBM lam
  refine ⟨u, hu, ?_⟩
  intro ν F s K _ hLip
  let ν := (AppendixCExtension.sampleProbability M).prod
    ((brownianStateLaw BM lam).prod (brownianStateLaw BM lam))
  let A := fun (k : ℕ) (z : AppendixCExtension.Sample M ×
      (AppendixCExtension.State × AppendixCExtension.State)) (f : AppendixCExtension.State) =>
    AppendixCExtension.sols M 0 ⟨(u k : ℝ), Nat.cast_nonneg _⟩ z.1 f
  let D := fun q k => ∫ z, |(AppendixCExtension.boundedStateCoordinates (A k z z.2.1) q : ℝ) -
    (AppendixCExtension.boundedStateCoordinates (A k z z.2.2) q : ℝ)| ∂ν
  let G := fun k => ∫ z, |F (AppendixCExtension.boundedStateCoordinates (A k z z.2.1)) -
    F (AppendixCExtension.boundedStateCoordinates (A k z z.2.2))| ∂ν
  constructor
  · intro k
    exact (brownian_cylinder_shared_driver_integral_bound_all_tilts M BM hBM lam F s K hLip
      ⟨(u k : ℝ), Nat.cast_nonneg _⟩).2.1
  ·
    change Tendsto G atTop (𝓝 0)
    -- The finite sum of coordinate expectations tends to zero.
    have hsum : Tendsto (fun k => ∑ q ∈ s, D q k) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        (tendsto_finsetSum s (fun q _ => (hcoord q).2))
    have hupper : Tendsto (fun k => K * ∑ q ∈ s, D q k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsum.const_mul K
    -- The integrated Lipschitz estimate squeezes the nonnegative cylinder gap.
    apply squeeze_zero (fun k => integral_nonneg fun _ => abs_nonneg _) _ hupper
    intro k
    exact (brownian_cylinder_shared_driver_integral_bound_all_tilts M BM hBM lam F s K hLip
      ⟨(u k : ℝ), Nat.cast_nonneg _⟩).2.2


/-- `brownian_shared_driver_cylinder_tendsto_all_tilts` and
`IsStationaryMarkovSemigroup.coupled_transition_tendsto`: centered bounded
cylinders decay in L² for the homogeneous Brownian state semigroup. -/
theorem brownian_cylinder_semigroup_tendsto_all_tilts
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) BM) (lam : ℝ)
    (K : ℝ≥0 → Kernel AppendixCExtension.State AppendixCExtension.State)
    (hread : ∀ t f, K t f = AppendixCExtension.sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)
    (hK : IsStationaryMarkovSemigroup
      (⟨brownianStateLaw BM lam, (brownian_state_law_invariant M BM hBM lam).2.2.1⟩ :
        ProbabilityMeasure AppendixCExtension.State) K)
    (F : C(AppendixCExtension.StateCube, ℝ)) (s : Finset ℚ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ f g : AppendixCExtension.State,
      |F (AppendixCExtension.boundedStateCoordinates f) -
        F (AppendixCExtension.boundedStateCoordinates g)| ≤
      L * ∑ q ∈ s, |(AppendixCExtension.boundedStateCoordinates f q : ℝ) -
        (AppendixCExtension.boundedStateCoordinates g q : ℝ)|) :
    let μ : ProbabilityMeasure AppendixCExtension.State :=
      ⟨brownianStateLaw BM lam, (brownian_state_law_invariant M BM hBM lam).2.2.1⟩
    let f := fun x : AppendixCExtension.State => F (AppendixCExtension.boundedStateCoordinates x)
    let hf : Measurable f := F.continuous.measurable.comp
      AppendixCExtension.continuous_boundedStateCoordinates.measurable
    let hb : ∀ x, ‖f x‖ ≤ ‖F‖ := fun x => F.norm_coe_le_norm (AppendixCExtension.boundedStateCoordinates x)
    Tendsto (fun t => ‖hK.operator t ((memLp_centered_bounded μ hf hb).toLp
      (fun x => f x - ∫ y, f y ∂(μ : Measure AppendixCExtension.State)))‖) atTop (𝓝 0) := by
  let := (AppendixCExtension.sample_probability_provider M).2.1
  let Q : ProbabilityMeasure (AppendixCExtension.Sample M) := ⟨AppendixCExtension.sampleProbability M, inferInstance⟩
  let A := fun (t : ℝ≥0) (z : AppendixCExtension.Sample M × AppendixCExtension.State) =>
    AppendixCExtension.sols M 0 ⟨(t : ℝ), t.2⟩ z.1 z.2
  have hA (t : ℝ≥0) : Measurable (A t) :=
    ((AppendixCExtension.readouts_measurable_provider M).1 0).2 ⟨(t : ℝ), t.2⟩
  have hmap (t : ℝ≥0) (f : AppendixCExtension.State) :
      K t f = Measure.map (fun ω => A t (ω, f)) (Q : Measure _) := by
    rw [hread]
    rfl
  let f : AppendixCExtension.State → ℝ := fun x => F (AppendixCExtension.boundedStateCoordinates x)
  have hf : Measurable f := F.continuous.measurable.comp
    AppendixCExtension.continuous_boundedStateCoordinates.measurable
  have hb : ∀ x, ‖f x‖ ≤ ‖F‖ := fun x => F.norm_coe_le_norm (AppendixCExtension.boundedStateCoordinates x)
  -- The common sequence is cofinal and its cylinder gaps vanish.
  obtain ⟨u, hu, hc⟩ :=
    brownian_shared_driver_cylinder_tendsto_all_tilts M ι U R P W hW hrecall Z hZ BM hBM lam
  let r : ℕ → ℝ≥0 := fun n => u n
  have hr : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop
  have hgap := (hc F s L hL hLip).2
  -- Use the literal readout and kernel identity in the L² coupling theorem.
  exact (hK.coupled_transition_tendsto Q A hA hmap hf hb r hr hgap).2


private theorem norm_mean_le_l2 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (v : Lp ℝ 2 μ) :
    ‖∫ x, v x ∂μ‖ ≤ ‖v‖ := by
  let one : Lp ℝ 2 μ := Lp.const 2 μ 1
  -- The mean is the inner product with the constant-one class.
  have he : @inner ℝ _ _ v one = ∫ x, v x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (1 : ℝ)] with x hx
    simp only [one, hx, RCLike.inner_apply, conj_trivial, Function.const_apply, one_mul]
  -- Cauchy–Schwarz and the probability normalization bound the mean.
  have hn : ‖one‖ = 1 := by
    change ‖Lp.const 2 μ (1 : ℝ)‖ = 1
    rw [Lp.norm_const' 2 μ (1 : ℝ) (by norm_num) (by norm_num)]
    simp only [Real.norm_eq_abs, abs_one, measureReal_def, measure_univ,
      ENNReal.toReal_one, Real.one_rpow, mul_one]
  simpa only [he, hn, mul_one] using (norm_inner_le_norm (𝕜 := ℝ) v one)


private theorem centered_approx_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (v w : Lp ℝ 2 μ)
    (hv : ∫ x, v x ∂μ = 0) :
    ‖(w - Lp.const 2 μ (∫ x, w x ∂μ)) - v‖ ≤ 2 * ‖w - v‖ := by
  let d : Lp ℝ 2 μ := w - v
  -- The mean of the approximation error is the mean of the approximant.
  have hd : ∫ x, d x ∂μ = ∫ x, w x ∂μ := by
    rw [integral_congr_ae (Lp.coeFn_sub w v)]
    simp only [Pi.sub_apply]
    rw [integral_sub ((Lp.memLp w).integrable (by norm_num))
      ((Lp.memLp v).integrable (by norm_num)), hv, sub_zero]
  have hm := norm_mean_le_l2 μ d
  rw [hd] at hm
  -- The norm of a constant equals its absolute value on a probability space.
  have hn (c : ℝ) : ‖Lp.const 2 μ c‖ = ‖c‖ := by
    rw [Lp.norm_const' 2 μ c (by norm_num) (by norm_num)]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one]
  have he : (w - Lp.const 2 μ (∫ x, w x ∂μ)) - v =
      d - Lp.const 2 μ (∫ x, w x ∂μ) := by
    dsimp only [d]
    abel
  rw [he]
  calc
    ‖d - Lp.const 2 μ (∫ x, w x ∂μ)‖ ≤ ‖d‖ + ‖Lp.const 2 μ (∫ x, w x ∂μ)‖ := norm_sub_le _ _
    _ ≤ ‖d‖ + ‖d‖ := by rw [hn]; gcongr
    _ = 2 * ‖w - v‖ := by dsimp only [d]; ring


/-- `brownian_cylinder_semigroup_tendsto_all_tilts` and `bounded_state_cylinders_dense`:
the actual homogeneous Brownian state semigroup sends every mean-zero L² class
to zero in norm as continuous time tends to infinity. -/
theorem brownian_state_semigroup_l2_tendsto_all_tilts
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) BM) (lam : ℝ)
    (K : ℝ≥0 → Kernel AppendixCExtension.State AppendixCExtension.State)
    (hread : ∀ t f, K t f = AppendixCExtension.sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)
    (hK : IsStationaryMarkovSemigroup
      (⟨brownianStateLaw BM lam, (brownian_state_law_invariant M BM hBM lam).2.2.1⟩ :
        ProbabilityMeasure AppendixCExtension.State) K)
    (v : Lp ℝ 2 (brownianStateLaw BM lam))
    (hv : ∫ x, v x ∂brownianStateLaw BM lam = 0) :
    Tendsto (fun t => ‖hK.operator t v‖) atTop (𝓝 0) := by
  let μ := brownianStateLaw BM lam
  let : IsProbabilityMeasure μ := (brownian_state_law_invariant M BM hBM lam).2.2.1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  -- Approximate v by a bounded cylinder before centering it.
  obtain ⟨F, s, L, hL, hf, hb, hLip, hfLp, hclose⟩ :=
    AppendixCExtension.bounded_state_cylinders_dense μ v (ε / 4) (by positivity)
  let f : AppendixCExtension.State → ℝ := fun x => F (AppendixCExtension.boundedStateCoordinates x)
  let w : Lp ℝ 2 μ := hfLp.toLp f
  let c : Lp ℝ 2 μ := w - Lp.const 2 μ (∫ x, w x ∂μ)
  have hcenter : ‖c - v‖ < ε / 2 := by
    have hbound := centered_approx_bound μ v w hv
    have hc : ‖w - v‖ < ε / 4 := hclose
    linarith only [hbound, hc]
  have hfb : ∀ x, ‖f x‖ ≤ ‖F‖ := fun x => by
    simpa only [Real.norm_eq_abs] using hb x
  have he : (memLp_centered_bounded
      (⟨μ, inferInstance⟩ : ProbabilityMeasure AppendixCExtension.State) hf hfb).toLp
      (fun x => f x - ∫ y, f y ∂μ) = c := by
    -- Centering the representative agrees with centering its L² class.
    have hint : (∫ x, w x ∂μ) = ∫ x, f x ∂μ :=
      integral_congr_ae hfLp.coeFn_toLp
    dsimp only [c, w]
    rw [hint, ← MemLp.toLp_const, ← MemLp.toLp_sub]
    congr 1
  have hdecay := brownian_cylinder_semigroup_tendsto_all_tilts M ι U R P W hW hrecall Z hZ
    BM hBM lam K hread hK F s L hL (by simpa only [AppendixCExtension.boundedStateCoordinates] using hLip)
  change Tendsto (fun t => ‖hK.operator t
    ((memLp_centered_bounded (⟨μ, inferInstance⟩ : ProbabilityMeasure AppendixCExtension.State)
      hf hfb).toLp (fun x => f x - ∫ y, f y ∂μ))‖) atTop (𝓝 0) at hdecay
  rw [he] at hdecay
  have hsmall := (Metric.tendsto_nhds.mp hdecay) (ε / 2) (by positivity)
  filter_upwards [hsmall] with t ht
  have ht' : ‖hK.operator t c‖ < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_norm] using ht
  have hcontract : ‖hK.operator t (v - c)‖ ≤ ‖v - c‖ := by
    -- Contract the approximation error under the Markov semigroup.
    calc
      ‖hK.operator t (v - c)‖ ≤ ‖hK.operator t‖ * ‖v - c‖ := (hK.operator t).le_opNorm _
      _ ≤ 1 * ‖v - c‖ := mul_le_mul_of_nonneg_right (hK.operator_norm t) (norm_nonneg _)
      _ = ‖v - c‖ := one_mul _
  have hdist : ‖v - c‖ < ε / 2 := by rwa [norm_sub_rev]
  have htotal : ‖hK.operator t v‖ < ε := by
    have hid : hK.operator t v = hK.operator t (v - c) + hK.operator t c := by
      calc
        _ = (hK.operator t) ((v - c) + c) := congrArg (hK.operator t) (by abel)
        _ = _ := (hK.operator t).map_add _ _
    rw [hid]
    exact (norm_add_le _ _).trans_lt (by linarith only [hcontract, hdist, ht'])
  simpa only [Real.dist_eq, sub_zero, abs_norm] using htotal


/-- `brownian_state_law_invariant`, `extension_markov_semigroup`, and
`brownian_state_semigroup_l2_tendsto_all_tilts`: the homogeneous SHE transition kernel
preserves the Brownian state law and decays on its mean-zero L² subspace. -/
theorem exists_brownian_state_semigroup_l2_mixing_all_tilts
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) BM) (lam : ℝ) :
    ∃ (K : ℝ≥0 → Kernel AppendixCExtension.State AppendixCExtension.State)
      (hK : IsStationaryMarkovSemigroup
        (⟨brownianStateLaw BM lam, (brownian_state_law_invariant M BM hBM lam).2.2.1⟩ :
          ProbabilityMeasure AppendixCExtension.State) K),
      (∀ t f, K t f = AppendixCExtension.sheKernel M 0 ⟨(t : ℝ), t.2⟩ f) ∧
      ∀ (v : Lp ℝ 2 (brownianStateLaw BM lam)),
        (∫ x, v x ∂brownianStateLaw BM lam) = 0 →
        Tendsto (fun t => ‖hK.operator t v‖) atTop (𝓝 0) := by
  let : IsProbabilityMeasure (brownianStateLaw BM lam) :=
    (brownian_state_law_invariant M BM hBM lam).2.2.1
  -- Invariance supplies the stationary kernel with the literal SHE readout.
  obtain ⟨K, hread, hK⟩ := AppendixCExtension.extension_markov_semigroup M
    (brownianStateLaw BM lam) (brownian_state_law_invariant M BM hBM lam).2.2.2
  refine ⟨K, hK, hread, ?_⟩
  -- Apply the density and contraction result to each mean-zero class.
  intro v hv
  exact brownian_state_semigroup_l2_tendsto_all_tilts M ι U R P W hW hrecall Z hZ BM hBM lam
    K hread hK v hv

end KPZErgodicity
