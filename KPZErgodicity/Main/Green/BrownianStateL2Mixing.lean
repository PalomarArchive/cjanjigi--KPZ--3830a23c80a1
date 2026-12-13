module

public import KPZErgodicity.Main.Green.BrownianStateL2MixingAllTilts

/-! Zero-tilt specializations of Brownian state mixing. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology ErgodicTheory
open scoped ENNReal NNReal

namespace KPZErgodicity

/-- `bounded_state_cylinders_dense`: the actual Brownian shared-driver test gap
is bounded in expectation by its finite sum of coordinate gaps. -/
theorem brownian_cylinder_shared_driver_integral_bound
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) BM)
    (F : C(AppendixCExtension.StateCube, ℝ)) (s : Finset ℚ) (K : ℝ)
    (hLip : ∀ f g : AppendixCExtension.State,
      |F (AppendixCExtension.boundedStateCoordinates f) -
        F (AppendixCExtension.boundedStateCoordinates g)| ≤
      K * ∑ q ∈ s, |(AppendixCExtension.boundedStateCoordinates f q : ℝ) -
        (AppendixCExtension.boundedStateCoordinates g q : ℝ)|)
    (t : ℝ≥0) :
    let μ := brownianStateLaw BM 0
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
  -- Specialize the all-tilt result to the original Brownian law.
  exact brownian_cylinder_shared_driver_integral_bound_all_tilts M BM hBM 0 F s K hLip t

/-- `exists_brownian_shared_noise_ratio_coupling` and
`brownian_shared_noise_coupling_law_transfer`: the literal evolved Brownian
states have vanishing bounded-coordinate gaps along one common sequence. -/
theorem brownian_shared_driver_coordinate_tendsto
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
    (hBM : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) BM) :
    ∃ (u : ℕ → ℕ), StrictMono u ∧
    let μ := (AppendixCExtension.sampleProbability M).prod
      ((brownianStateLaw BM 0).prod (brownianStateLaw BM 0))
    let gap := fun (k : ℕ) (q : ℚ)
        (z : AppendixCExtension.Sample M × (AppendixCExtension.State × AppendixCExtension.State)) =>
      |(AppendixCExtension.boundedStateCoordinates
          (AppendixCExtension.sols M 0 ⟨(u k : ℝ), Nat.cast_nonneg _⟩ z.1 z.2.1) q : ℝ) -
       (AppendixCExtension.boundedStateCoordinates
          (AppendixCExtension.sols M 0 ⟨(u k : ℝ), Nat.cast_nonneg _⟩ z.1 z.2.2) q : ℝ)|
    ∀ q : ℚ,
      (∀ k, Integrable (gap k q) μ) ∧
      Tendsto (fun k => ∫ z, gap k q z ∂μ) atTop (𝓝 0) := by
  -- Specialize the all-tilt result to the original Brownian law.
  exact brownian_shared_driver_coordinate_tendsto_all_tilts M ι U R P W hW hrecall Z hZ BM hBM 0

/-- `brownian_shared_driver_coordinate_tendsto` and
`brownian_cylinder_shared_driver_integral_bound`: all bounded coordinate
cylinders have vanishing shared-driver gaps along one common sequence. -/
theorem brownian_shared_driver_cylinder_tendsto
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
    (hBM : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) BM) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      let ν := (AppendixCExtension.sampleProbability M).prod
        ((brownianStateLaw BM 0).prod (brownianStateLaw BM 0))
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
  -- Specialize the all-tilt result to the original Brownian law.
  exact brownian_shared_driver_cylinder_tendsto_all_tilts M ι U R P W hW hrecall Z hZ BM hBM 0

/-- `brownian_shared_driver_cylinder_tendsto` and
`IsStationaryMarkovSemigroup.coupled_transition_tendsto`: centered bounded
cylinders decay in L² for the homogeneous Brownian state semigroup. -/
theorem brownian_cylinder_semigroup_tendsto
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
    (hBM : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) BM)
    (K : ℝ≥0 → Kernel AppendixCExtension.State AppendixCExtension.State)
    (hread : ∀ t f, K t f = AppendixCExtension.sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)
    (hK : IsStationaryMarkovSemigroup
      (⟨brownianStateLaw BM 0, (brownian_state_law_invariant M BM hBM 0).2.2.1⟩ :
        ProbabilityMeasure AppendixCExtension.State) K)
    (F : C(AppendixCExtension.StateCube, ℝ)) (s : Finset ℚ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ f g : AppendixCExtension.State,
      |F (AppendixCExtension.boundedStateCoordinates f) -
        F (AppendixCExtension.boundedStateCoordinates g)| ≤
      L * ∑ q ∈ s, |(AppendixCExtension.boundedStateCoordinates f q : ℝ) -
        (AppendixCExtension.boundedStateCoordinates g q : ℝ)|) :
    let μ : ProbabilityMeasure AppendixCExtension.State :=
      ⟨brownianStateLaw BM 0, (brownian_state_law_invariant M BM hBM 0).2.2.1⟩
    let f := fun x : AppendixCExtension.State => F (AppendixCExtension.boundedStateCoordinates x)
    let hf : Measurable f := F.continuous.measurable.comp
      AppendixCExtension.continuous_boundedStateCoordinates.measurable
    let hb : ∀ x, ‖f x‖ ≤ ‖F‖ := fun x => F.norm_coe_le_norm (AppendixCExtension.boundedStateCoordinates x)
    Tendsto (fun t => ‖hK.operator t ((memLp_centered_bounded μ hf hb).toLp
      (fun x => f x - ∫ y, f y ∂(μ : Measure AppendixCExtension.State)))‖) atTop (𝓝 0) := by
  -- Specialize the all-tilt result to the original Brownian law.
  exact brownian_cylinder_semigroup_tendsto_all_tilts M ι U R P W hW hrecall Z hZ BM hBM 0 K hread hK F s L hL hLip

/-- `brownian_cylinder_semigroup_tendsto` and `bounded_state_cylinders_dense`:
the actual homogeneous Brownian state semigroup sends every mean-zero L² class
to zero in norm as continuous time tends to infinity. -/
theorem brownian_state_semigroup_l2_tendsto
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
    (hBM : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) BM)
    (K : ℝ≥0 → Kernel AppendixCExtension.State AppendixCExtension.State)
    (hread : ∀ t f, K t f = AppendixCExtension.sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)
    (hK : IsStationaryMarkovSemigroup
      (⟨brownianStateLaw BM 0, (brownian_state_law_invariant M BM hBM 0).2.2.1⟩ :
        ProbabilityMeasure AppendixCExtension.State) K)
    (v : Lp ℝ 2 (brownianStateLaw BM 0))
    (hv : ∫ x, v x ∂brownianStateLaw BM 0 = 0) :
    Tendsto (fun t => ‖hK.operator t v‖) atTop (𝓝 0) := by
  -- Specialize the all-tilt result to the original Brownian law.
  exact brownian_state_semigroup_l2_tendsto_all_tilts M ι U R P W hW hrecall Z hZ BM hBM 0 K hread hK v hv

/-- `brownian_state_law_invariant`, `extension_markov_semigroup`, and
`brownian_state_semigroup_l2_tendsto`: the homogeneous SHE transition kernel
preserves the Brownian state law and decays on its mean-zero L² subspace. -/
theorem exists_brownian_state_semigroup_l2_mixing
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
    (hBM : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) BM) :
    ∃ (K : ℝ≥0 → Kernel AppendixCExtension.State AppendixCExtension.State)
      (hK : IsStationaryMarkovSemigroup
        (⟨brownianStateLaw BM 0, (brownian_state_law_invariant M BM hBM 0).2.2.1⟩ :
          ProbabilityMeasure AppendixCExtension.State) K),
      (∀ t f, K t f = AppendixCExtension.sheKernel M 0 ⟨(t : ℝ), t.2⟩ f) ∧
      ∀ (v : Lp ℝ 2 (brownianStateLaw BM 0)),
        (∫ x, v x ∂brownianStateLaw BM 0) = 0 →
        Tendsto (fun t => ‖hK.operator t v‖) atTop (𝓝 0) := by
  -- Specialize the all-tilt result to the original Brownian law.
  exact exists_brownian_state_semigroup_l2_mixing_all_tilts M ι U R P W hW hrecall Z hZ BM hBM 0

end KPZErgodicity
