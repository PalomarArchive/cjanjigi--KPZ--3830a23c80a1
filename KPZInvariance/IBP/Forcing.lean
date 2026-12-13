module

public import KPZInvariance.IBP.ForcingAux
public import GaussianAnalysis.Isonormal.HilbertBasis
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Forcing Gaussian integration by parts with frozen path tests; [BI-3.2]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

/-- Apply directional Gaussian IBP after freezing `X₁` from `x₁`; [BI-3.2],
proof in [BI-5.2]. Here `A(x)=⟨c⟩_x`, `Q=F(Yε)L(X₁)/Zε(x₁)`, and `dQ`
contains both the chain and normalization terms. The scalar-section domain
and both integrability requirements are supplied by K4, not assumed here.
The equality includes zero directions. The real density is guarded by `D`. -/
theorem forcing_frozen_path_ibp_provider {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F)
    (x₁ : ℝ) (X₁ : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hX₁ : X₁ ⟨0, le_rfl, T.2⟩ = x₁) :
    let c := polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .forcing X₁)
    let D := polymerDomain S b φ ε s T ν x₁
    let μ := P.comap (Subtype.val : D → Ω)
    ∃ (Z : Ω → PositiveProfile) (A : ℝ × Ω → ℝ),
      IsMollifiedPartitionC1Version S b φ ε s T ν Z ∧
      IsPolymerShiftInsertionVersion S b φ ε s T ν c A ∧
      (∀ ω, Integrable (fun x => deriv f.1 x * A (x, ω))) ∧
      let L := fun ω : D => pathWeight S b φ ε s T X₁ ω.1 /
        (mollifiedPartition S b φ ε s T ν x₁ ω.1).toReal
      let Q := fun ω : D => F (slopePairing f (Z ω.1)) * L ω
      let dQ := fun ω : D =>
        (deriv F (slopePairing f (Z ω.1)) *
          (-(∫ x, deriv f.1 x * A (x, ω.1))) +
          F (slopePairing f (Z ω.1)) * (c X₁ - A (x₁, ω.1))) * L ω
      Integrable (fun ω : D => S.W (pathKernelDerivative φ ε s T X₁) ω.1 * Q ω) μ ∧
      Integrable dQ μ ∧
      (∫ ω : D, S.W (pathKernelDerivative φ ε s T X₁) ω.1 * Q ω ∂μ) =
        ∫ ω : D, dQ ω ∂μ := by
  classical
  intro c D μ
  -- Work on the full-measure positive finite partition domain.
  have hd := (mollifiedPartition_domain_ae_provider P S b φ ε hε s T hT ν).2 x₁
  have hm : Measure.map (Subtype.val : D → Ω) μ = P := by
    rw [map_comap_subtype_coe hd.1, Measure.restrict_eq_self_of_ae_mem hd.2.1]
  have he := MeasurableEmbedding.subtype_coe hd.1
  have hmp : MeasurePreserving (Subtype.val : D → Ω) μ P := ⟨measurable_subtype_coe, hm⟩
  have hae {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω : D ∂μ, p ω.1 := by
    rw [← hm] at hp
    exact he.ae_map_iff.mp hp
  let g := polymerInsertionDirection φ ε s T .forcing X₁
  by_cases hg : g = 0
  · -- A zero direction has zero insertion, mean, and derivative.
    have hc (X) : c X = 0 := by
      change inner ℝ (polymerLogKernel φ ε s T X) g = 0
      rw [hg, inner_zero_right]
    have hk : pathKernelDerivative φ ε s T X₁ = 0 := by
      have hh := congrArg (fun v : PolymerGaussianSpace => v.fst) hg
      exact hh
    obtain ⟨Z, mZ, hZsmooth, hZ⟩ :=
      exists_mollifiedPartition_c1_provider P S b φ ε hε s T hT ν
    refine ⟨Z, fun _ => 0,
      ⟨mZ, hZsmooth, ?_⟩, ⟨measurable_const, ?_⟩, ?_, ?_⟩
    · intro x
      exact (hZ x).mono fun ω hω => ⟨hω.1, (hω.2 hω.1).2.1⟩
    · intro x
      filter_upwards [hZ x] with ω hω
      refine ⟨hω.1, fun _ => ?_⟩
      have hc₀ : c = fun _ => 0 := funext hc
      rw [hc₀]
      exact ⟨integrable_zero _ _ _, (integral_zero _ _).symm⟩
    · intro ω
      simp only [mul_zero]
      exact integrable_zero _ _ _
    · dsimp only
      have hwzero : ∀ᵐ ω ∂P, S.W 0 ω = 0 :=
        (S.white_noise.2.2.2.1 0 0 0 0).mono fun ω hω => by
          simpa only [zero_smul, add_zero, zero_mul] using hω
      have hleft : (fun ω : D => S.W (pathKernelDerivative φ ε s T X₁) ω.1 *
          (F (slopePairing f (Z ω.1)) *
            (pathWeight S b φ ε s T X₁ ω.1 /
              (mollifiedPartition S b φ ε s T ν x₁ ω.1).toReal))) =ᵐ[μ] 0 := by
        filter_upwards [hae hwzero] with ω hω
        simp only [hk, hω, zero_mul, Pi.zero_apply]
      have hright : (fun ω : D =>
          (deriv F (slopePairing f (Z ω.1)) * (-(∫ x, deriv f.1 x * (0 : ℝ))) +
            F (slopePairing f (Z ω.1)) * (c X₁ - 0)) *
            (pathWeight S b φ ε s T X₁ ω.1 /
              (mollifiedPartition S b φ ε s T ν x₁ ω.1).toReal)) = 0 := by
        funext ω
        simp only [hc, mul_zero, integral_zero, neg_zero, sub_self, zero_add,
          zero_mul, Pi.zero_apply]
      refine ⟨(integrable_zero _ _ _).congr hleft.symm, ?_, ?_⟩
      · rw [hright]; exact integrable_zero _ _ _
      · rw [integral_congr_ae hleft, hright]
  · -- Choose countable Gaussian coordinates and K1's initial-noise realization.
    have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
    obtain ⟨w, hw, ⟨β⟩⟩ := GaussianAnalysis.exists_countable_hilbertBasis
      (H := PolymerGaussianSpace)
    have : Countable w := hw
    let : Encodable w := Encodable.ofCountable w
    obtain ⟨ζ, hζ, _⟩ := exists_brownian_interval_realization_provider P S
    let V := polymerGaussianProcess S ζ
    have hV := polymer_gaussian_process_isonormal_provider P S ζ hζ.2.2.1 hζ.2.2.2.2
    obtain ⟨_, M, _, _, _, _, hc⟩ :=
      polymer_insertion_direction_bounds_provider φ ε s T .forcing
    obtain ⟨_, _, _, Z, A, Q, Y, q, mZ, mA, _, _, mq, hZsmooth, _, hA,
        hAf, _, _, _, hqC, _, hQ, hiQ, hid, hver, _⟩ :=
      exists_polymer_directional_sections_provider P S b β ζ hζ.2.1 hζ.2.2.1
        hζ.2.2.2.2 φ ε hε s T hT ν ⟨g, hg⟩ M (hc X₁) f F hF x₁ X₁ hX₁
    -- Directional Gaussian integration by parts on the original probability space.
    have hibp := hV.integral_directional_derivative_provider P V ⟨g, hg⟩
      (fun _ : Ω => ()) measurable_const (indepFun_const_right _ _)
      Q q mq hqC hQ hiQ hid
    have hz₀ : ∀ᵐ ω ∂P, (ζ 0 : Ω → ℝ) ω = 0 :=
      (hζ.2.2.1.2.2.2.1 0 0 0 0).mono fun ω hω => by
        simpa only [zero_smul, add_zero, zero_mul] using hω
    have hW : V g =ᵐ[P] S.W (pathKernelDerivative φ ε s T X₁) := by
      filter_upwards [hz₀] with ω hω
      change S.W (pathKernelDerivative φ ε s T X₁) ω + (ζ 0 : Ω → ℝ) ω = _
      rw [hω, add_zero]
    refine ⟨Z, fun z => A z.1 z.2,
      ⟨mZ, hZsmooth, ?_⟩, ⟨mA, ?_⟩, hAf, ?_⟩
    · intro x
      exact (hA x).mono fun ω hω => ⟨hω.1, (hω.2 hω.1).1⟩
    · intro x
      exact (hA x).mono fun ω hω => ⟨hω.1, fun h => (hω.2 h).2⟩
    · dsimp only
      have hleft : (fun ω : D => V g ω.1 * Q ω.1) =ᵐ[μ]
          (fun ω : D => S.W (pathKernelDerivative φ ε s T X₁) ω.1 *
            (F (slopePairing f (Z ω.1)) *
              (pathWeight S b φ ε s T X₁ ω.1 /
                (mollifiedPartition S b φ ε s T ν x₁ ω.1).toReal))) := by
        filter_upwards [hae hver, hae hW] with ω hω hw
        rw [hw, hω.2.1]
        ring
      have hright := (hae hver).mono fun ω hω => hω.2.2
      have hi₁ : Integrable (fun ω : D => V g ω.1 * Q ω.1) μ := by
        exact hmp.integrable_comp_of_integrable hiQ
      have hi₂ : Integrable (fun ω : D =>
          GaussianAnalysis.gaussianDirectionalDerivative V ⟨g, hg⟩ (fun _ : Ω => ()) q ω.1) μ := by
        exact hmp.integrable_comp_of_integrable hid
      refine ⟨hi₁.congr hleft, hi₂.congr hright, ?_⟩
      rw [← integral_congr_ae hleft, ← integral_congr_ae hright]
      calc
        (∫ ω : D, V g ω.1 * Q ω.1 ∂μ) = ∫ ω, V g ω * Q ω ∂P := by
          exact hmp.integral_comp he (fun ω => V g ω * Q ω)
        _ = ∫ ω, GaussianAnalysis.gaussianDirectionalDerivative V ⟨g, hg⟩
            (fun _ : Ω => ()) q ω ∂P := hibp.2.2
        _ = _ := by
          exact (hmp.integral_comp he (GaussianAnalysis.gaussianDirectionalDerivative V ⟨g, hg⟩ (fun _ : Ω => ()) q)).symm

/-- The forcing identity of [BI-3.2], with all path, spatial and environment
integrability conclusions. `A(x,ω)` is a measurable version of `⟨W(k'_X)⟩_x`;
`B((x₁,x₂),ω)` is a measurable version of `⟨∫₀ᵀ Rε'(D_v)dv⟩_(x₁,x₂)`.
Both are characterized on the actual polymer domains. The bound on the
right side retains `T M N |f(x₁)f'(x₂)|` for any bounds `M` on `Rε'`
and `N` on `F'`. K7b combines this equality with K6 and the Itô formula;
its `f,F,ε,s,T` and environment are exactly those displayed here. -/
theorem forcing_ibp_provider {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F) :
    ∃ (Z : Ω → PositiveProfile) (A : ℝ × Ω → ℝ) (B : (ℝ × ℝ) × Ω → ℝ),
      IsMollifiedPartitionC1Version S b φ ε s T ν Z ∧
      IsForcingInsertionVersion S b φ ε s T ν A ∧
      IsForcingCovarianceInsertionVersion S b φ ε s T ν B ∧
      (∀ᵐ ω ∂P, Integrable (fun x => f.1 x * A (x, ω))) ∧
      Integrable (fun q : ℝ × Ω => f.1 q.1 * A q) ((volume : Measure ℝ).prod P) ∧
      Integrable (fun ω => F (slopePairing f (Z ω)) *
        (∫ x, f.1 x * A (x, ω))) P ∧
      (∀ x : ℝ × ℝ, Integrable (fun ω =>
        deriv F (slopePairing f (Z ω)) * B (x, ω)) P) ∧
      Integrable (fun q : (ℝ × ℝ) × Ω => f.1 q.1.1 * deriv f.1 q.1.2 *
        (deriv F (slopePairing f (Z q.2)) * B q))
          ((volume : Measure (ℝ × ℝ)).prod P) ∧
      Integrable (fun x : ℝ × ℝ => f.1 x.1 * deriv f.1 x.2 *
        (∫ ω, deriv F (slopePairing f (Z ω)) * B (x, ω) ∂P)) ∧
      (∀ (M N : ℝ), 0 ≤ M → 0 ≤ N →
        (∀ z, |deriv (φ.covariance ε) z| ≤ M) → (∀ y, |deriv F y| ≤ N) →
        ∀ x : ℝ × ℝ, ∀ᵐ ω ∂P,
          |f.1 x.1 * deriv f.1 x.2 *
            (deriv F (slopePairing f (Z ω)) * B (x, ω))| ≤
              (T : ℝ) * M * N * |f.1 x.1 * deriv f.1 x.2|) ∧
      (∫ ω, F (slopePairing f (Z ω)) * (∫ x, f.1 x * A (x, ω)) ∂P) =
        ∫ x : ℝ × ℝ, f.1 x.1 * deriv f.1 x.2 *
          (∫ ω, deriv F (slopePairing f (Z ω)) * B (x, ω) ∂P) := by
  classical
  -- Realize the two noises once for the shared joint directional identity.
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨w, hw, ⟨β⟩⟩ := GaussianAnalysis.exists_countable_hilbertBasis
    (H := PolymerGaussianSpace)
  have : Countable w := hw
  let : Encodable w := Encodable.ofCountable w
  obtain ⟨ζ, hζ, _⟩ := exists_brownian_interval_realization_provider P S
  let V := polymerGaussianProcess S ζ
  let g := polymerInsertionDirection φ ε s T .forcing
  have hV := polymer_gaussian_process_isonormal_provider P S ζ hζ.2.2.1 hζ.2.2.2.2
  obtain ⟨Z, mZ, hZsmooth, hz⟩ := exists_mollifiedPartition_c1_provider P S b φ ε hε s T hT ν
  have hZ : IsMollifiedPartitionC1Version S b φ ε s T ν Z :=
    ⟨mZ, hZsmooth, fun x => (hz x).mono fun _ h => ⟨h.1, (h.2 h.1).2.1⟩⟩
  have hza (x) : ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
      (Z ω).1 x = (mollifiedPartition S b φ ε s T ν x ω).toReal :=
    hZ.2.2 x
  obtain ⟨A, hA⟩ := exists_forcing_insertion_version P S b φ ε hε s T hT ν Z mZ hza
  obtain ⟨B, hB, C, hC, bB, U, mU, bU, hU, hBU⟩ :=
    exists_forcing_covariance_version P S b φ ε s T ν Z mZ hza
  have mY := measurable_slopePairing_version f Z mZ
  have mF := hF.1.continuous.measurable.comp mY
  have mF' := (hF.1.continuous_deriv le_rfl).measurable.comp mY
  obtain ⟨N, hN⟩ := hF.2
  have hN0 : 0 ≤ N := (norm_nonneg (F 0)).trans (hN 0).1
  have bF (y) : |F y| ≤ N := by simpa only [Real.norm_eq_abs] using (hN y).1
  have bF' (y) : |deriv F y| ≤ N := by simpa only [Real.norm_eq_abs] using (hN y).2
  have hf : Integrable f.1 := f.2.1.continuous.integrable_of_hasCompactSupport f.2.2
  have hf' : Integrable (deriv f.1) :=
    (f.2.1.continuous_deriv (by simp)).integrable_of_hasCompactSupport f.2.2.deriv
  have hiA := forcing_insertion_spatial_integrable P S b φ ε hε s T hT ν f A hA
  have hiLeft : Integrable (fun ω => F (slopePairing f (Z ω)) * (∫ x, f.1 x * A (x, ω))) P :=
    hiA.integral_prod_right.bdd_mul mF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => (hN _).1)
  let R := fun q : (ℝ × ℝ) × Ω => f.1 q.1.1 * deriv f.1 q.1.2 *
    (deriv F (slopePairing f (Z q.2)) * B q)
  have mR : Measurable R :=
    (((f.2.1.continuous.measurable.comp measurable_fst.fst).mul
      ((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst.snd))).mul
      ((mF'.comp measurable_snd).mul hB.1)
  have bFB (x ω) : ‖deriv F (slopePairing f (Z ω)) * B (x, ω)‖ ≤ N * C := by
    rw [norm_mul, Real.norm_eq_abs (B _)]
    exact mul_le_mul (hN _).2 (bB x ω) (abs_nonneg _) hN0
  have hiFB (x : ℝ × ℝ) : Integrable
      (fun ω => deriv F (slopePairing f (Z ω)) * B (x, ω)) P :=
    Integrable.of_bound (mF'.mul (hB.1.comp measurable_prodMk_left)).aestronglyMeasurable
      (N * C) (Filter.Eventually.of_forall (bFB x))
  have hff := hf.mul_prod hf'
  have hiR : Integrable R ((volume : Measure (ℝ × ℝ)).prod P) := by
    apply (hff.abs.mul_prod (integrable_const (N * C) : Integrable (fun _ : Ω => N * C) P)).mono'
      mR.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun q => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (bFB q.1 q.2) (abs_nonneg _)
  have hiR' : Integrable (fun x : ℝ × ℝ => f.1 x.1 * deriv f.1 x.2 *
      (∫ ω, deriv F (slopePairing f (Z ω)) * B (x, ω) ∂P)) := by
    simpa only [R, integral_const_mul] using hiR.integral_prod_left
  refine ⟨Z, A, B, hZ, hA, hB, hiA.prod_left_ae, hiA, hiLeft, hiFB, hiR, hiR', ?_, ?_⟩
  · -- Every derivative bound propagates through the actual two-polymer average.
    intro M N hM hN hbM hbN x
    filter_upwards [hB.2 x.1 x.2] with ω hω
    have h₁ := hω.1
    have h₂ := hω.2.1
    let μ₁ := polymerLaw S b φ ε s T ν x.1 ⟨ω, h₁⟩
    let μ₂ := polymerLaw S b φ ε s T ν x.2 ⟨ω, h₂⟩
    have : IsProbabilityMeasure μ₁ := (polymerLaw_probability_provider P S b φ ε s T ν x.1 ⟨ω, h₁⟩).2.2
    have : IsProbabilityMeasure μ₂ := (polymerLaw_probability_provider P S b φ ε s T ν x.2 ⟨ω, h₂⟩).2.2
    have hbI (q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
        ‖forcingCovarianceIntegral φ ε T q.1 q.2‖ ≤ (T : ℝ) * M := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (T : ℝ)) (fun v _ =>
          show ‖deriv (φ.covariance ε) (q.2.IccExtend T.2 v - q.1.IccExtend T.2 v)‖ ≤ M from by
            simpa only [Real.norm_eq_abs] using hbM _)
      simpa only [forcingCovarianceIntegral, sub_zero, NNReal.abs_eq, mul_comm] using hh
    have bb : |B (x, ω)| ≤ (T : ℝ) * M := by
      rw [(hω.2.2 h₁ h₂).2]
      simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
        norm_integral_le_of_norm_le_const (μ := μ₁.prod μ₂) (Filter.Eventually.of_forall hbI)
    rw [abs_mul, abs_mul (deriv F _) (B _)]
    calc
      _ ≤ |f.1 x.1 * deriv f.1 x.2| * (N * ((T : ℝ) * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hbN _) bb (abs_nonneg _) hN) (abs_nonneg _)
      _ = _ := by ring
  · -- First prove the forcing identity at each fixed initial point.
    have hfixed (x₁ : ℝ) :
        (∫ ω, F (slopePairing f (Z ω)) * A (x₁, ω) ∂P) =
          ∫ x₂, deriv f.1 x₂ * (∫ ω, deriv F (slopePairing f (Z ω)) * B ((x₁, x₂), ω) ∂P) := by
      let ρ := referencePathLaw ν T x₁
      have : IsProbabilityMeasure ρ := by unfold ρ referencePathLaw; infer_instance
      let L := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
        pathWeight S b φ ε s T q.1 q.2 / (Z q.2).1 x₁
      let J := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => ∫ x, deriv f.1 x * U (q.1, x, q.2)
      let D := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
        (deriv F (slopePairing f (Z q.2)) * J q +
          F (slopePairing f (Z q.2)) * U (q.1, x₁, q.2)) * L q
      let G := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
        GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernelDerivative φ ε s T q.1) q.2 *
          (F (slopePairing f (Z q.2)) * L q)
      have hw := pathWeight_joint_provider P S b φ ε s T
      have mz : Measurable (fun ω => (Z ω).1 x₁) :=
        (ContinuousMap.measurable_eval _).comp (measurable_subtype_coe.comp mZ)
      have mL : Measurable L := hw.2.2.2.1.div (mz.comp measurable_snd)
      have mJ : Measurable J := by
        have mm : Measurable (fun q : ℝ × (C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω) =>
            deriv f.1 q.1 * U (q.2.1, q.1, q.2.2)) :=
          ((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst).mul
            (mU.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)))
        exact mm.stronglyMeasurable.integral_prod_left'.measurable
      have mUx : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => U (q.1, x₁, q.2)) :=
        mU.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      have hJb (X ω) : |J (X, ω)| ≤ C * ∫ x, |deriv f.1 x| := by
        have hb := norm_integral_le_of_norm_le (f := fun x : ℝ => deriv f.1 x * U (X, x, ω))
          (hf'.abs.const_mul C) (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul]
            simpa only [mul_comm] using mul_le_mul_of_nonneg_left (bU X x ω) (abs_nonneg (deriv f.1 x)))
        calc
          |J (X, ω)| = ‖∫ x, deriv f.1 x * U (X, x, ω)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x, C * |deriv f.1 x| := hb
          _ = _ := integral_const_mul _ _
      have hiUX (X ω) : Integrable (fun x => deriv f.1 x * U (X, x, ω)) :=
        (hf'.abs.const_mul C).mono'
          (((f.2.1.continuous_deriv (by simp)).measurable.mul
            (mU.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul]
            simpa only [mul_comm] using mul_le_mul_of_nonneg_left (bU X x ω) (abs_nonneg (deriv f.1 x)))
      -- K4 provides joint absolute integrability of the density and insertion.
      obtain ⟨Z', Q', L', mZ', _, _, hz', hv', hiL', _, _, _, _⟩ :=
        polymer_directional_products_integrable_provider P S b φ ε hε s T hT ν f F hF x₁
      have hZZ := positive_profile_versions_ae_eq P Z' Z mZ' mZ (fun x => by
        filter_upwards [hz' x, hza x] with ω h₁ h₂
        exact h₁.2.trans h₂.2.symm)
      have hv : ∀ᵐ q ∂ρ.prod P, L' q = L q ∧
          Q' q = F (slopePairing f (Z q.2)) * L q := by
        have hh : ∀ᵐ q ∂ρ.prod P, Z' q.2 = Z q.2 ∧
            (Z q.2).1 x₁ = (mollifiedPartition S b φ ε s T ν x₁ q.2).toReal :=
          (measurePreserving_snd (μ := ρ) (ν := P)).quasiMeasurePreserving.ae
            (hZZ.and ((hza x₁).mono fun _ h => h.2))
        filter_upwards [hv', hh] with q hq hh
        refine ⟨?_, ?_⟩
        · change L' q = _ / _
          rw [hh.2]
          exact hq.2.1
        · rw [hq.2.2, hh.1]
          congr 1
          change L' q = _ / _
          rw [hh.2]
          exact hq.2.1
      have hiL : Integrable L (ρ.prod P) := hiL'.congr (hv.mono fun _ h => h.1)
      -- Apply scalar IBP and Fubini once to the joint directional package.
      obtain ⟨_, _, _, Zj, Aj, Qj, Dj, mZj, mAj, _, _, hzj, _, haj, _,
          hverj, hiGj, hiDj, hsections⟩ :=
        polymer_directional_derivative_joint_integrable_provider P S b β ζ hζ.2.1 hζ.2.2.1
          hζ.2.2.2.2 φ ε hε s T hT ν .forcing f F hF x₁
      have he := integral_frozen_directional_sections ρ P V hV β g Qj Dj hiGj hiDj hsections
      have hZZj := positive_profile_versions_ae_eq P Zj Z mZj mZ (fun x => by
        filter_upwards [hzj x, hza x] with ω h₁ h₂
        exact h₁.2.trans h₂.2.symm)
      -- The forcing contraction identifies the joint mean with the negative covariance mean.
      have hAA (X x) : (fun ω => Aj (X, x, ω)) =ᵐ[P] fun ω => -U (X, x, ω) := by
        filter_upwards [haj X x, hza x, hU X x] with ω ha hz hu
        rcases hz with ⟨hdom, hz⟩
        rw [(ha hdom).2, integral_polymerLaw P S b φ ε s T ν x ⟨ω, hdom⟩ _ (ha hdom).1,
          hu.2, hz, ← neg_div, ← integral_neg]
        congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun Y => by
          change pathWeight S b φ ε s T Y ω *
            polymerShiftCoefficient φ ε s T (polymerInsertionDirection φ ε s T .forcing X) Y =
              -(forcingCovarianceIntegral φ ε T X Y * pathWeight S b φ ε s T Y ω)
          rw [forcing_shift_coefficient_eq_provider]
          ring
      have mAjx (X) : Measurable (fun q : ℝ × Ω => Aj (X, q.1, q.2)) :=
        mAj.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
      have hInt (X) := integral_versions_ae volume P
        (fun q : ℝ × Ω => deriv f.1 q.1 * Aj (X, q.1, q.2))
        (fun q : ℝ × Ω => -(deriv f.1 q.1 * U (X, q.1, q.2)))
        (((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst).mul (mAjx X))
        ((((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst).mul
          (mU.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))).neg)
        (fun x => (hAA X x).mono fun ω hω => by
          change Aj (X, x, ω) = -U (X, x, ω) at hω
          change deriv f.1 x * Aj (X, x, ω) = -(deriv f.1 x * U (X, x, ω))
          rw [hω, mul_neg])
        (Filter.Eventually.of_forall fun ω => (hiUX X ω).neg)
      have mIj : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
          ∫ x, deriv f.1 x * Aj (q.1, x, q.2)) := by
        have mm := ((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst).mul
          (mAj.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)))
        exact mm.stronglyMeasurable.integral_prod_left'.measurable
      have hspace : ∀ᵐ q ∂ρ.prod P, (∫ x, deriv f.1 x * Aj (q.1, x, q.2)) = -J q :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun mIj mJ.neg)).mpr
          (Filter.Eventually.of_forall fun X => (hInt X).mono fun ω h => by
            simpa only [Pi.neg_apply, J, integral_neg] using h.2.2)
      have hax : ∀ᵐ q ∂ρ.prod P, Aj (q.1, x₁, q.2) = -U (q.1, x₁, q.2) :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
          (mAj.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) mUx.neg)).mpr
          (Filter.Eventually.of_forall fun X => hAA X x₁)
      have mGj := measurable_insertion_evaluation P V hV β g
        (polymer_insertion_direction_bounds_provider φ ε s T .forcing).1
      have hcoord : ∀ᵐ q ∂ρ.prod P, GaussianAnalysis.basisSeriesRepresentative β V (g q.1) q.2 =
          GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernelDerivative φ ε s T q.1) q.2 :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun mGj hw.2.1)).mpr
          (Filter.Eventually.of_forall fun X => polymer_insertion_process_agreement P S b β ζ
            hζ.2.1 hζ.2.2.1 hζ.2.2.2.2 φ ε s T .forcing X)
      have hzprod := (measurePreserving_snd (μ := ρ) (ν := P)).quasiMeasurePreserving.ae
        (hZZj.and (hza x₁))
      have hleft : (fun q => GaussianAnalysis.basisSeriesRepresentative β V (g q.1) q.2 * Qj q)
          =ᵐ[ρ.prod P] G := by
        filter_upwards [hverj, hcoord, hzprod] with q hv hc hz
        dsimp only [G, L]
        rw [hc, hv.2.1, hz.1, hz.2.2]
        ring
      have hright : Dj =ᵐ[ρ.prod P] D := by
        filter_upwards [hverj, hzprod, hspace, hax] with q hv hz hi ha
        rw [hv.2.2, hz.1, hi, ha, (forcing_self_contraction_provider φ ε s T q.1).2]
        dsimp only [D, L]
        rw [hz.2.2]
        ring
      have hiG : Integrable G (ρ.prod P) := hiGj.congr hleft
      have hiD : Integrable D (ρ.prod P) := hiDj.congr hright
      have hGD : (∫ ω, ∫ X, G (X, ω) ∂ρ ∂P) = ∫ ω, ∫ X, D (X, ω) ∂ρ ∂P := by
        rw [← integral_integral_swap (f := fun X ω => G (X, ω)) hiG,
          ← integral_integral_swap (f := fun X ω => D (X, ω)) hiD,
          ← integral_prod _ hiG, ← integral_prod _ hiD]
        exact (integral_congr_ae hleft).symm.trans (he.trans (integral_congr_ae hright))
      -- Identify the path average of the forcing insertion.
      have hGavg : (fun ω => ∫ X, G (X, ω) ∂ρ) =ᵐ[P]
          fun ω => F (slopePairing f (Z ω)) * A (x₁, ω) := by
        filter_upwards [hA.2 x₁, hza x₁] with ω ha hz₁
        have he := (integral_withDensity_normalized ρ
          (fun X => pathWeight S b φ ε s T X ω)
          (fun X => GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernelDerivative φ ε s T X) ω)
          (hw.2.2.2.1.comp (f := fun X => (X, ω)) measurable_prodMk_right)
          (fun X => (hw.2.2.2.2 X ω).2.1.le) _ ha.1.1 ha.1.2 (ha.2 ha.1).1).2
        change (∫ X, GaussianAnalysis.basisSeriesRepresentative b S.W
          (pathKernelDerivative φ ε s T X) ω ∂polymerLaw S b φ ε s T ν x₁ ⟨ω, ha.1⟩) = _ at he
        rw [(ha.2 ha.1).2, he, ← mul_div_assoc, ← integral_const_mul, ← integral_div]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun X => by dsimp only [G, L]; rw [hz₁.2]; ring
      -- The outer polymer mean is the two-path version B.
      have havg (x₂) : (fun ω => ∫ X, L (X, ω) * U (X, x₂, ω) ∂ρ) =ᵐ[P]
          fun ω => B ((x₁, x₂), ω) := by
        filter_upwards [hBU x₁ x₂, hza x₁] with ω hb hz₁
        have he := (integral_withDensity_normalized ρ (fun X => pathWeight S b φ ε s T X ω)
          (fun X => U (X, x₂, ω))
          (hw.2.2.2.1.comp (f := fun X => (X, ω)) measurable_prodMk_right)
          (fun X => (hw.2.2.2.2 X ω).2.1.le) _ hz₁.1.1 hz₁.1.2 (hb hz₁.1).1).2
        change (∫ X, U (X, x₂, ω) ∂polymerLaw S b φ ε s T ν x₁ ⟨ω, hz₁.1⟩) = _ at he
        rw [(hb hz₁.1).2, he, ← integral_div]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun X => by dsimp only [L]; rw [hz₁.2]; ring
      have hdiag : ∀ᵐ ω ∂P, B ((x₁, x₁), ω) = 0 := by
        filter_upwards [hB.2 x₁ x₁] with ω hb
        rw [(hb.2.2 hb.1 hb.1).2]
        have hh := (forcing_exchange_cancellation_provider P S b φ ε s T ν x₁ ⟨ω, hb.1⟩).2
        simp_rw [forcing_shift_coefficient_eq_provider] at hh
        simpa only [integral_neg, neg_eq_zero] using hh
      have hiLω := hiL.prod_left_ae
      have mLU : Measurable (fun q : ℝ × Ω =>
          ∫ X, L (X, q.2) * U (X, q.1, q.2) ∂ρ) := by
        have mm : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × (ℝ × Ω) => L (q.1, q.2.2)) :=
          mL.comp (measurable_fst.prodMk measurable_snd.snd)
        exact (mm.mul (mU.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)))).stronglyMeasurable.integral_prod_left'.measurable
      have hsp := integral_versions_ae volume P
        (fun q : ℝ × Ω => deriv f.1 q.1 * (∫ X, L (X, q.2) * U (X, q.1, q.2) ∂ρ))
        (fun q => deriv f.1 q.1 * B ((x₁, q.1), q.2))
        (((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst).mul mLU)
        (((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst).mul
          (hB.1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
        (fun x => (havg x).mono fun ω h => congrArg (fun a => deriv f.1 x * a) h)
        (Filter.Eventually.of_forall fun ω => (hf'.abs.const_mul C).mono'
          (((f.2.1.continuous_deriv (by simp)).measurable.mul
            (hB.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul]
            simpa only [mul_comm] using mul_le_mul_of_nonneg_left (bB (x₁, x) ω) (abs_nonneg _)))
      have hDavg : (fun ω => ∫ X, D (X, ω) ∂ρ) =ᵐ[P] fun ω =>
          deriv F (slopePairing f (Z ω)) * (∫ x₂, deriv f.1 x₂ * B ((x₁, x₂), ω)) := by
        filter_upwards [hiLω, havg x₁, hdiag, hsp] with ω hil hav hd hs
        have hiJ : Integrable (fun X => L (X, ω) * J (X, ω)) ρ :=
          (hil.abs.mul_const (C * (∫ x, |deriv f.1 x|))).mono'
            ((mL.comp measurable_prodMk_right).mul (mJ.comp measurable_prodMk_right)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun X => by
              change ‖L (X, ω) * J (X, ω)‖ ≤ |L (X, ω)| * (C * ∫ x, |deriv f.1 x|)
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left (hJb X ω) (abs_nonneg _))
        have hiUx : Integrable (fun X => L (X, ω) * U (X, x₁, ω)) ρ :=
          hil.mul_bdd (mUx.comp measurable_prodMk_right).aestronglyMeasurable
            (Filter.Eventually.of_forall fun X => by
              change ‖U (X, x₁, ω)‖ ≤ C
              simpa only [Real.norm_eq_abs] using bU X x₁ ω)
        have hji := integral_weighted_bounded_kernel ρ volume (fun X => L (X, ω)) (deriv f.1)
          hil hf' (fun q => U (q.1, q.2, ω))
          (mU.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) C
          (fun q => bU q.1 q.2 ω)
        calc
          _ = (∫ X, deriv F (slopePairing f (Z ω)) * (L (X, ω) * J (X, ω)) +
              F (slopePairing f (Z ω)) * (L (X, ω) * U (X, x₁, ω)) ∂ρ) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun X => by dsimp only [D]; ring
          _ = deriv F (slopePairing f (Z ω)) * (∫ X, L (X, ω) * J (X, ω) ∂ρ) +
              F (slopePairing f (Z ω)) * (∫ X, L (X, ω) * U (X, x₁, ω) ∂ρ) := by
            rw [integral_add (hiJ.const_mul _) (hiUx.const_mul _), integral_const_mul, integral_const_mul]
          _ = _ := by rw [hav, hd, mul_zero, add_zero, hji, hs.2.2]
      calc
        _ = ∫ ω, ∫ X, G (X, ω) ∂ρ ∂P := (integral_congr_ae hGavg).symm
        _ = ∫ ω, ∫ X, D (X, ω) ∂ρ ∂P := hGD
        _ = ∫ ω, deriv F (slopePairing f (Z ω)) * (∫ x₂, deriv f.1 x₂ * B ((x₁, x₂), ω)) ∂P :=
          integral_congr_ae hDavg
        _ = _ := by
          have hi : Integrable (fun q : ℝ × Ω => deriv f.1 q.1 *
              (deriv F (slopePairing f (Z q.2)) * B ((x₁, q.1), q.2))) ((volume : Measure ℝ).prod P) := by
            apply (hf'.abs.mul_prod (integrable_const (N * C) : Integrable (fun _ : Ω => N * C) P)).mono'
              ((((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst).mul
                ((mF'.comp measurable_snd).mul
                  (hB.1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))).aestronglyMeasurable)
            exact Filter.Eventually.of_forall fun q => by
              change ‖deriv f.1 q.1 * (deriv F (slopePairing f (Z q.2)) * B ((x₁, q.1), q.2))‖ ≤ _
              rw [norm_mul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (bFB (x₁, q.1) q.2) (abs_nonneg _)
          calc
            _ = ∫ ω, (∫ x₂, deriv f.1 x₂ * (deriv F (slopePairing f (Z ω)) * B ((x₁, x₂), ω))) ∂P := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall fun ω => by
                dsimp only
                rw [← integral_const_mul]; congr 1; funext x₂; ring
            _ = ∫ x₂, ∫ ω, deriv f.1 x₂ * (deriv F (slopePairing f (Z ω)) * B ((x₁, x₂), ω)) ∂P :=
              (integral_integral_swap (f := fun x₂ ω => deriv f.1 x₂ *
                (deriv F (slopePairing f (Z ω)) * B ((x₁, x₂), ω))) hi).symm
            _ = _ := by simp only [integral_const_mul]
    -- Finally exchange spatial and environment integration using the proved bounds.
    have hiLA : Integrable (fun q : ℝ × Ω => F (slopePairing f (Z q.2)) * (f.1 q.1 * A q))
        ((volume : Measure ℝ).prod P) := hiA.bdd_mul (mF.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => (hN _).1)
    calc
      _ = ∫ x₁, f.1 x₁ * (∫ ω, F (slopePairing f (Z ω)) * A (x₁, ω) ∂P) := by
        calc
          _ = ∫ ω, (∫ x₁, F (slopePairing f (Z ω)) * (f.1 x₁ * A (x₁, ω))) ∂P := by
            simp only [integral_const_mul]
          _ = ∫ x₁, ∫ ω, F (slopePairing f (Z ω)) * (f.1 x₁ * A (x₁, ω)) ∂P :=
            (integral_integral_swap (f := fun x₁ ω => F (slopePairing f (Z ω)) *
              (f.1 x₁ * A (x₁, ω))) hiLA).symm
          _ = _ := by
            congr 1; funext x₁; rw [← integral_const_mul]
            congr 1; funext ω; ring
      _ = ∫ x₁, ∫ x₂, f.1 x₁ * deriv f.1 x₂ *
          (∫ ω, deriv F (slopePairing f (Z ω)) * B ((x₁, x₂), ω) ∂P) := by
        simp only [hfixed, integral_const_mul, mul_assoc]
      _ = _ := (integral_prod _ hiR').symm

end KPZInvariance
