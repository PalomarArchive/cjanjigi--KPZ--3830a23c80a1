module

public import KPZInvariance.Limits.CoupledPartitionAux
public import KPZInvariance.Moments.SuperpositionInverse

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

/-- Both partitions in the coupled limit have squared L² norm at most
`C_T exp(2|x|)`, uniformly in `0 < ε ≤ 1`; [BI-6.1]. The constant is chosen
before the mollifier, time origin, start, reference law, basis and realization.
Positivity, finiteness and the real-integral identifications are conclusions.
The integrated-initial-data gamma majorant includes order zero. -/
theorem coupledPartition_uniform_second_moments_provider
    (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Encodable ι]
        (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
        (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (φ : GaussianAnalysis.RealMollifier) (s : ℝ) (ν : StandardWienerLaw)
        (Z : GreensCDRP.NormalizedGreenField Ω),
        GreensCDRP.IsNormalizedGreenField P S.W Z → ∀ x : ℝ,
      ((∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
        (∀ᵐ ω ∂P,
          ω ∈ polymerDomain S b φ ε s T ν x ∧
          Integrable (fun X => pathWeight S b φ ε s T X ω)
            (referencePathLaw ν T x) ∧
          (mollifiedPartition S b φ ε s T ν x ω).toReal =
            ∫ X, pathWeight S b φ ε s T X ω ∂referencePathLaw ν T x) ∧
        MemLp (fun ω => (mollifiedPartition S b φ ε s T ν x ω).toReal) 2 P ∧
        Integrable (fun ω => (mollifiedPartition S b φ ε s T ν x ω).toReal ^ 2) P ∧
        (∫ ω, (mollifiedPartition S b φ ε s T ν x ω).toReal ^ 2 ∂P) ≤
          C * Real.exp (2 * |x|)) ∧
      (∀ᵐ ω ∂P,
        0 < GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) ∧
        GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) < ⊤ ∧
        Integrable (fun y => GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
          (lt_add_of_pos_right s hT) * initialProfile (S.B ω) 0 y) ∧
        (GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal =
          ∫ y, GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
            (lt_add_of_pos_right s hT) * initialProfile (S.B ω) 0 y) ∧
      MemLp (fun ω => (GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal) 2 P ∧
      Integrable (fun ω => (GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal ^ 2) P ∧
      (∫ ω, (GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal ^ 2 ∂P) ≤
          C * Real.exp (2 * |x|)) := by
  classical
  let τ : {a : ℝ // 0 < a} := ⟨T, hT⟩
  obtain ⟨C, hC, hkernels⟩ := exists_initial_chaos_kernels_provider τ
  let H := ∑' n, Real.sqrt (initialChaosMajorant τ n)
  refine ⟨C * H ^ 2 + 1, by positivity, ?_⟩
  intro Ω ι _ _ P _ _ S b φ s ν Z hZ x
  obtain ⟨K, Kε, hk⟩ := hkernels P S φ s
  choose hKernel hKernelε hKernelBound _ _ hConvolvedBound _ using hk
  choose I hI using GreensCDRP.Provider.exists_isMultipleWienerIntegral Ω P S.W S.white_noise
  choose E hE _ using fun n => exists_initialKernelL2_uncurry_provider P n
  -- Pull the joint initial-data kernels back to nested chronological sections.
  have hbound {Q : ℕ → Lp ℝ 2 P} {V : Lp ℝ 2 P}
      (hs : HasSum Q V)
      (hb : ∀ n, ‖Q n‖ ^ 2 ≤ C * Real.exp (2 * |x|) * initialChaosMajorant τ n) :
      ‖V‖ ^ 2 ≤ (C * H ^ 2 + 1) * Real.exp (2 * |x|) := by
    have hn := norm_hasSum_le_initialChaosMajorant τ (C * Real.exp (2 * |x|))
      (by positivity) hs hb
    have hh : 0 ≤ H := tsum_nonneg (fun n => Real.sqrt_nonneg _)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hh)).mpr hn
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ C * Real.exp (2 * |x|))] at hsq
    dsimp only [H] at hsq ⊢
    nlinarith only [hsq, Real.exp_pos (2 * |x|)]
  constructor
  · intro ε hε
    obtain ⟨G, U, L, F, Q, V, _, _, _, _, _, _, _, _, _, _, _, _, hFlit,
      _, hnorm, _, _, hdomain, hrep, _, hsum, _⟩ :=
      exists_mollifiedPartition_chronological_expansion_provider P S b I hI φ ε hε s T hT ν x
    have heq (n : ℕ) : E n (F n) =
        φ.convolveSpatialL2 (P.prod (volume : Measure (Fin n → ℝ))) n ε (Kε ε x n) := by
      apply initialKernel_uncurry_eq P n (E n) (hE n)
      have hc := convolveSpatialL2_initialChaosKernel_provider P S φ ε n s τ x
        (Kε ε x n) (hKernelε x n ε)
      filter_upwards [hFlit n, jointKernel_ae_sections P n hc] with ω hf hc
      filter_upwards [hf, hc] with z hf hc
      obtain ⟨hb, hi, hf⟩ := hf
      obtain ⟨hb', hi', hc⟩ := hc
      exact hf.trans hc.symm
    have hn (n : ℕ) : ‖Q n‖ ^ 2 ≤ C * Real.exp (2 * |x|) * initialChaosMajorant τ n := by
      rw [hnorm n, ← (E n).norm_map, heq]
      exact hConvolvedBound x n ε hε
    have hr : (V : Ω → ℝ) =ᵐ[P] fun ω => (mollifiedPartition S b φ ε s T ν x ω).toReal := by
      filter_upwards [hdomain, hrep] with ω hd hr
      exact hr hd.1
    have hm := (memLp_congr_ae hr).mp (Lp.memLp V)
    refine ⟨?_, hm, hm.integrable_sq, ?_⟩
    · filter_upwards [hdomain, hr] with ω hd hr
      exact ⟨hd.1, hd.2.1, hr ▸ hd.2.2⟩
    · calc
        _ = ∫ ω, V ω ^ 2 ∂P := integral_congr_ae (hr.fun_comp (fun r : ℝ => r ^ 2)).symm
        _ = ‖V‖ ^ 2 := (PathLaws.integral_sq_eq_norm_sq V).2
        _ ≤ _ := hbound hsum hn
  · obtain ⟨A, U, F, Q, V, _, _, _, _, _, _, _, _, _, hFlit, _, hnorm,
      _, _, _, hsum, hrep, hdomain⟩ :=
      exists_greenSuperposition_chronological_expansion_provider P S Z hZ I hI s τ x
    have heq (n : ℕ) : E n (F n) = K x n := by
      apply initialKernel_uncurry_eq P n (E n) (hE n)
      filter_upwards [hFlit n, jointKernel_ae_sections P n (hKernel x n)] with ω hf hk
      filter_upwards [hf, hk] with z hf hk
      obtain ⟨hb, hf⟩ := hf
      obtain ⟨hb', hk⟩ := hk
      exact hf.trans hk.symm
    have hn (n : ℕ) : ‖Q n‖ ^ 2 ≤ C * Real.exp (2 * |x|) * initialChaosMajorant τ n := by
      rw [hnorm n, ← (E n).norm_map, heq]
      exact hKernelBound x n
    have hr : (V : Ω → ℝ) =ᵐ[P] fun ω =>
        (GreensCDRP.superposition (Z ω) 1 s (s + T) x (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal := by
      filter_upwards [hdomain] with ω hd
      rw [hd.2.2, ENNReal.toReal_ofReal hd.1.le]
    have hm := (memLp_congr_ae hr).mp (Lp.memLp V)
    refine ⟨?_, hm, hm.integrable_sq, ?_⟩
    · filter_upwards [hdomain, hrep, hr] with ω hd hp hr
      refine ⟨?_, hd.2.1.lt_top, hp.1, hr ▸ hp.2⟩
      rw [hd.2.2]
      exact ENNReal.ofReal_pos.mpr hd.1
    · calc
        _ = ∫ ω, V ω ^ 2 ∂P := integral_congr_ae (hr.fun_comp (fun r : ℝ => r ^ 2)).symm
        _ = ‖V‖ ^ 2 := (PathLaws.integral_sq_eq_norm_sq V).2
        _ ≤ _ := hbound hsum hn



/-- Mollifying the forcing and the Brownian initial height in the same
setting gives `Zε(x) → Z(t,x | s,exp(B))` in L²; [BI-6.1]. The target Green
field is driven by the original W. The conclusion is the vanishing expected
squared error, with L² membership, integrability and positive finite domains.
Fixed-order convergence, the common chaos action and uniform summable tails
prove the limit; none of those proof steps is assumed. -/
theorem mollifiedPartition_tendsto_greenSuperposition_L2_provider
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (s : ℝ) (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (ν : StandardWienerLaw)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z) (x : ℝ) :
    (∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
      (∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x) ∧
      MemLp (fun ω => (mollifiedPartition S b φ ε s T ν x ω).toReal) 2 P ∧
      Integrable (fun ω => ((mollifiedPartition S b φ ε s T ν x ω).toReal -
        (GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal) ^ 2) P) ∧
    (∀ᵐ ω ∂P,
      0 < GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) ∧
      GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) < ⊤) ∧
    MemLp (fun ω => (GreensCDRP.superposition (Z ω) 1 s (s + T) x
      (lt_add_of_pos_right s hT)
      (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal) 2 P ∧
    Tendsto (fun ε : {a : ℝ // 0 < a} =>
      ∫ ω, ((mollifiedPartition S b φ ε s T ν x ω).toReal -
        (GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal) ^ 2 ∂P)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  classical
  let τ : {a : ℝ // 0 < a} := ⟨T, hT⟩
  let l := comap (Subtype.val : {a : ℝ // 0 < a} → ℝ) (𝓝[>] (0 : ℝ))
  let D := {ε : {a : ℝ // 0 < a} // ε.1 ≤ 1}
  let ld : Filter D := comap Subtype.val l
  obtain ⟨C, hC, hbounds⟩ := coupledPartition_uniform_second_moments_provider T hT
  have hb := hbounds Ω ι P S b φ s ν Z hZ x
  refine ⟨?_, hb.2.1.mono (fun _ h => ⟨h.1, h.2.1⟩), hb.2.2.1, ?_⟩
  · intro ε hε
    exact ⟨((hb.1 ε hε).1.mono (fun _ h => h.1)), (hb.1 ε hε).2.1,
      (((hb.1 ε hε).2.1).sub hb.2.2.1).integrable_sq⟩
  choose I hI using GreensCDRP.Provider.exists_isMultipleWienerIntegral Ω P S.W S.white_noise
  obtain ⟨J, hJ, _, hJi, _⟩ := exists_initialChaosAction_provider P S I hI
  choose E hE _ using fun n => exists_initialKernelL2_uncurry_provider P n
  obtain ⟨C₀, hC₀, hker⟩ := exists_initial_chaos_kernels_provider τ
  obtain ⟨K, Kε, hk⟩ := hker P S φ s
  choose hKernel hKernelε _ _ _ hConvolvedBound hConvolvedLimit using hk
  -- The accepted Green expansion identifies the limiting series.
  obtain ⟨A, U, F, Q, V, _, _, _, _, _, _, _, _, _, hFlit, hact, _,
    _, _, _, hsum, _, hdomain⟩ :=
    exists_greenSuperposition_chronological_expansion_provider P S Z hZ I hI s τ x
  have heq (n : ℕ) : E n (F n) = K x n := by
    apply initialKernel_uncurry_eq P n (E n) (hE n)
    filter_upwards [hFlit n, jointKernel_ae_sections P n (hKernel x n)] with ω hf hk
    filter_upwards [hf, hk] with z hf hk
    obtain ⟨hb, hf⟩ := hf
    obtain ⟨hb', hk⟩ := hk
    exact hf.trans hk.symm
  -- Work on the scales at most one; this set is a neighborhood of zero.
  choose Gε Uε Lε Fε Qε Vε _ _ _ _ _ _ _ _ _ _ _ _ hFlitε hactε hnormε _ _
      hdomainε hrepε _ hsumε _ using fun ε : D =>
    exists_mollifiedPartition_chronological_expansion_provider P S b I hI φ ε.1 ε.2 s T hT ν x
  have heqε (ε : D) (n : ℕ) : E n (Fε ε n) =
      φ.convolveSpatialL2 (P.prod (volume : Measure (Fin n → ℝ))) n ε.1 (Kε ε.1 x n) := by
    apply initialKernel_uncurry_eq P n (E n) (hE n)
    have hc := convolveSpatialL2_initialChaosKernel_provider P S φ ε.1 n s τ x
      (Kε ε.1 x n) (hKernelε x n ε.1)
    filter_upwards [hFlitε ε n, jointKernel_ae_sections P n hc] with ω hf hc
    filter_upwards [hf, hc] with z hf hc
    obtain ⟨hb, hi, hf⟩ := hf
    obtain ⟨hb', hi', hc⟩ := hc
    exact hf.trans hc.symm
  -- Fixed-order convergence: the common chaos action is an isometry on differences.
  have hfixed (n : ℕ) : Tendsto (fun ε : D => Qε ε n) ld (𝓝 (Q n)) := by
    obtain ⟨hF, hQ⟩ := hact n
    choose hFε hQε using fun ε : D => hactε ε n
    have hdist (ε : D) : ‖Qε ε n - Q n‖ =
        ‖φ.convolveSpatialL2 (P.prod (volume : Measure (Fin n → ℝ))) n ε.1
          (Kε ε.1 x n) - K x n‖ := by
      rw [hQε ε J hJ, hQ J hJ, (hJi n _ _).2,
        ← (E n).norm_map, map_sub, heqε, heq]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp_rw [hdist]
    exact tendsto_iff_norm_sub_tendsto_zero.mp
      ((hConvolvedLimit x n).comp (tendsto_comap : Tendsto (Subtype.val : D → _) ld l))
  have hn (ε : D) (n : ℕ) : ‖Qε ε n‖ ^ 2 ≤
      C₀ * Real.exp (2 * |x|) * initialChaosMajorant τ n := by
    rw [hnormε ε n, ← (E n).norm_map, heqε]
    exact hConvolvedBound x n ε.1 ε.2
  -- Uniform tails: the summable Gamma envelope permits the limit of the full series.
  have hlim : Tendsto Vε ld (𝓝 V) :=
    tendsto_hasSum_initialChaosMajorant τ (C₀ * Real.exp (2 * |x|))
      (by positivity) hsumε hsum hfixed (Eventually.of_forall hn)
  have hr : (V : Ω → ℝ) =ᵐ[P] fun ω =>
      (GreensCDRP.superposition (Z ω) 1 s (s + T) x (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal := by
    filter_upwards [hdomain] with ω hd
    rw [hd.2.2, ENNReal.toReal_ofReal hd.1.le]
  have hrε (ε : D) : (Vε ε : Ω → ℝ) =ᵐ[P] fun ω =>
      (mollifiedPartition S b φ ε.1 s T ν x ω).toReal := by
    filter_upwards [hdomainε ε, hrepε ε] with ω hd hr
    exact hr hd.1
  have hi (ε : D) :
      (∫ ω, ((mollifiedPartition S b φ ε.1 s T ν x ω).toReal -
        (GreensCDRP.superposition (Z ω) 1 s (s + T) x (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal) ^ 2 ∂P) =
      ‖Vε ε - V‖ ^ 2 := by
    rw [← (PathLaws.integral_sq_eq_norm_sq (Vε ε - V)).2]
    apply integral_congr_ae
    filter_upwards [hrε ε, hr, Lp.coeFn_sub (Vε ε) V] with ω he hv hs
    rw [hs, Pi.sub_apply, he, hv]
  have ht : Tendsto (fun ε : D =>
      ∫ ω, ((mollifiedPartition S b φ ε.1 s T ν x ω).toReal -
        (GreensCDRP.superposition (Z ω) 1 s (s + T) x (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal) ^ 2 ∂P)
      ld (𝓝 0) := by
    simp_rw [hi]
    simpa only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hlim).pow 2
  have hlarge : Set.range (Subtype.val : D → {a : ℝ // 0 < a}) ∈ l := by
    have ht : Tendsto (Subtype.val : {a : ℝ // 0 < a} → ℝ) l (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε hε
    exact ⟨⟨ε, hε.le⟩, rfl⟩
  exact (tendsto_comap'_iff hlarge).mp ht



/-- Fatou along an almost surely convergent subsequence transfers [BI-4.3]
to the coupled limit: `E Z(x)^(-p) ≤ C(T,p,φ) exp(p²|x|/2)`; [BI-6.1].
The same constant bounds every mollified partition, recording the uniform
input already supplied by K12c. The constant precedes the scale, start,
time origin, basis and realization. Positivity, finiteness and integrability
are conclusions; K15b uses order two for logarithm convergence. -/
theorem coupledPartition_uniform_inverse_moments_provider
    (φ : GaussianAnalysis.RealMollifier) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Encodable ι]
        (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
        (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (s : ℝ) (ν : StandardWienerLaw) (Z : GreensCDRP.NormalizedGreenField Ω),
        GreensCDRP.IsNormalizedGreenField P S.W Z → ∀ x : ℝ,
      ((∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
        (∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x) ∧
        Integrable (fun ω => (mollifiedPartition S b φ ε s T ν x ω).toReal ^ (-p)) P ∧
        (∫ ω, (mollifiedPartition S b φ ε s T ν x ω).toReal ^ (-p) ∂P) ≤
          C * Real.exp (p ^ 2 * |x| / 2)) ∧
      (∀ᵐ ω ∂P,
        0 < GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) ∧
        GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) < ⊤) ∧
      Integrable (fun ω => (GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal ^ (-p)) P ∧
      (∫ ω, (GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal ^ (-p) ∂P) ≤
          C * Real.exp (p ^ 2 * |x| / 2)) := by
  obtain ⟨C, hC, hbudget⟩ := mollifiedPartition_uniform_inverse_moments_provider φ T hT p hp
  refine ⟨C, hC, ?_⟩
  intro Ω ι _ _ P _ _ S b s ν Z hZ x
  have hlim := mollifiedPartition_tendsto_greenSuperposition_L2_provider P S b φ s T hT ν Z hZ x
  refine ⟨?_, hlim.2.1, ?_⟩
  · intro ε hε
    exact (hbudget Ω ι P S b ε hε s ν).2 x
  -- Select scales decreasing to zero, then an almost surely convergent subsequence.
  let ε (n : ℕ) : {a : ℝ // 0 < a} := ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
  have hε (n : ℕ) : (ε n).1 ≤ 1 := by
    exact (inv_le_one₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hseq : Tendsto ε atTop
      (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
    apply tendsto_comap_iff.mpr
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => (ε n).2⟩
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let f (n : ℕ) (ω : Ω) := (mollifiedPartition S b φ (ε n) s T ν x ω).toReal
  let g (ω : Ω) := (GreensCDRP.superposition (Z ω) 1 s (s + T) x
    (lt_add_of_pos_right s hT)
    (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal
  obtain ⟨k, _hk, hsub⟩ := exists_subseq_ae_of_integral_sq_tendsto P
    (fun n => (hlim.1 (ε n) (hε n)).2.1) hlim.2.2.1
    ⟨fun n => (hlim.1 (ε n) (hε n)).2.2, hlim.2.2.2.comp hseq⟩
  have hpos : ∀ᵐ ω ∂P, 0 < g ω := by
    filter_upwards [hlim.2.1] with ω hω
    exact ENNReal.toReal_pos hω.1.ne' hω.2.ne
  have hi (n : ℕ) : Integrable (fun ω => f (k n) ω ^ (-p)) P :=
    ((hbudget Ω ι P S b (ε (k n)) (hε (k n)) s ν).2 x).2.1
  have hb (n : ℕ) : (∫ ω, f (k n) ω ^ (-p) ∂P) ≤
      C * Real.exp (p ^ 2 * |x| / 2) :=
    ((hbudget Ω ι P S b (ε (k n)) (hε (k n)) s ν).2 x).2.2
  -- Positivity makes the negative power continuous at the limiting value.
  have ht : ∀ᵐ ω ∂P, Tendsto (fun n => f (k n) ω ^ (-p)) atTop (𝓝 (g ω ^ (-p))) := by
    filter_upwards [hsub, hpos] with ω hω hpω
    exact (Real.continuousAt_rpow_const (g ω) (-p) (Or.inl hpω.ne')).tendsto.comp hω
  -- Fatou retains the same constant as the uniform mollified bound.
  exact integrable_nonneg_limit_of_uniform_integral P (by positivity) hi
    (fun n => ae_of_all _ fun ω => Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (ae_of_all _ fun ω => Real.rpow_nonneg ENNReal.toReal_nonneg _) hb ht



end KPZInvariance

end
