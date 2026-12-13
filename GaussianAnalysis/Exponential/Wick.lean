module

public import GaussianAnalysis.Exponential.WickAux

/-! # Bounded-kernel Wick mixtures -/

@[expose] public section

namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory TopologicalSpace
open MeasureTheory.Measure
open scoped ENNReal

/-- Conditional expectation contracts the second moment of the same scalar
version, as used for projected Wick mixtures in [BI-4.3]. -/
theorem condExp_l2_contraction {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω)
    (z z_m : Ω → ℝ) (hz : MemLp z 2 P) (he : P[z | m] =ᵐ[P] z_m) :
    MemLp z_m 2 P ∧ Integrable (fun ω => z_m ω ^ 2) P ∧
      (∫ ω, z_m ω ^ 2 ∂P) ≤ ∫ ω, z ω ^ 2 ∂P := by
  -- Transfer L² membership to the specified conditional version.
  have hm : MemLp z_m 2 P := (hz.condExp (m := m) (by norm_num)).ae_eq he
  refine ⟨hm, hm.integrable_sq, ?_⟩
  -- Conditional Jensen bounds its second moment by that of the original version.
  have hi : Integrable (fun ω => ‖z ω‖ ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hz.integrable_sq
  have hc := integral_norm_condExp_rpow_le (m := m) (by norm_num : (1 : ℝ) ≤ 2) hi
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hc
  exact (integral_congr_ae (he.fun_comp (fun u => u ^ 2))).symm.trans_le hc

/-- Orthogonal projection after conditional expectation contracts the second
moment of the specified Hilbert-vector version, as used in [BI-4.3]. -/
theorem starProjection_condExp_l2_contraction {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω) (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (M M_m : Ω → H) (hM : MemLp M 2 P)
    (he : (fun ω => K.starProjection (P[M | m] ω)) =ᵐ[P] M_m) :
    MemLp M_m 2 P ∧ Integrable (fun ω => ‖M_m ω‖ ^ 2) P ∧
      (∫ ω, ‖M_m ω‖ ^ 2 ∂P) ≤ ∫ ω, ‖M ω‖ ^ 2 ∂P := by
  -- Both operators preserve L²; keep the supplied projected version.
  have hcond := hM.condExp (m := m) (by norm_num)
  have hm : MemLp M_m 2 P := (K.starProjection.comp_memLp' hcond).ae_eq he
  refine ⟨hm, hm.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0), ?_⟩
  -- First contract the projection, then apply conditional Jensen.
  have hi : Integrable (fun ω => ‖M ω‖ ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_two] using
      hM.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hc := integral_norm_condExp_rpow_le (m := m) (by norm_num : (1 : ℝ) ≤ 2) hi
  simp only [Real.rpow_two] at hc
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hcond.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)) ?_) hc
  filter_upwards [he] with ω hω
  rw [← hω]
  exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le _) 2

section BoundedKernelMixtures
variable {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
variable [MeasurableSpace Ω] [MeasurableSpace A]

/-- A probability mixture of bounded Hilbert tests has mean one and second
moment equal to the two-test overlap exponential. All path and noise
integrals are integrable. The witness `z` is identified by its guarded graph.
Used for the bridge partition in BI-4.3. -/
theorem integral_wick_mixture_and_sq_provider
    {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (hjoint : Measurable (fun z : H × Ω => W z.1 z.2))
    (ν : Measure A) [IsProbabilityMeasure ν]
    (k : A → H) (hk : Measurable k)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ a, ‖k a‖ ≤ R) :
    ∃ z : Ω → ℝ,
      IsWickMixture P W ν k z ∧
      Integrable z P ∧
      MemLp z 2 P ∧
      Integrable (fun ω => z ω ^ 2) P ∧
      Integrable (fun a : A × A => Real.exp (inner ℝ (k a.1) (k a.2))) (ν.prod ν) ∧
      (∫ ω, z ω ∂P) = 1 ∧
      (∫ ω, z ω ^ 2 ∂P) =
        ∫ a : A × A, Real.exp (inner ℝ (k a.1) (k a.2)) ∂(ν.prod ν) := by
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  -- Use coefficient one in the common two-replica Fubini calculation.
  have hm := (wick_weighted_moments P W hW hjoint ν k hk R hR hbound
    (fun _ => (1 : ℝ)) measurable_const 1 zero_le_one (fun _ => by simp)).2
  simp only [smul_eq_mul, mul_one, real_inner_self_eq_norm_sq, norm_one, one_pow,
    one_mul] at hm
  refine ⟨fun ω => ∫ a, wickExp W (k a) ω ∂ν, ?_, hm.2.1, hm.2.2.1, ?_, ?_,
    ?_, ?_⟩
  · filter_upwards [hm.1.prod_left_ae] with ω hi
    exact ⟨hi, rfl⟩
  · simpa only [Real.norm_eq_abs, sq_abs] using hm.2.2.2.1
  · simpa using hm.2.2.2.2.1
  · simpa using hm.2.2.2.2.2.1
  · simpa only [Real.norm_eq_abs, sq_abs] using hm.2.2.2.2.2.2

/-- The Hilbert-vector Wick mixture is Bochner integrable along almost
every parameter section and square integrable in the environment. Its
second moment is the overlap times its exponential, with no positivity
assumption on individual overlaps. The witness `M` is identified by its
guarded graph. This is the identity for `M` in BI-4.3. -/
theorem integral_norm_sq_wick_vector_mixture_provider
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (hjoint : Measurable (fun z : H × Ω => W z.1 z.2))
    (ν : Measure A) [IsProbabilityMeasure ν]
    (k : A → H) (hk : Measurable k)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ a, ‖k a‖ ≤ R) :
    ∃ M : Ω → H,
      IsWickVectorMixture P W ν k M ∧
      Integrable M P ∧
      MemLp M 2 P ∧
      Integrable (fun ω => ‖M ω‖ ^ 2) P ∧
      Integrable (fun a : A × A => inner ℝ (k a.1) (k a.2) *
        Real.exp (inner ℝ (k a.1) (k a.2))) (ν.prod ν) ∧
      (∫ ω, ‖M ω‖ ^ 2 ∂P) =
        ∫ a : A × A, inner ℝ (k a.1) (k a.2) *
          Real.exp (inner ℝ (k a.1) (k a.2)) ∂(ν.prod ν) := by
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  -- The coefficient is the kernel itself, so its contraction is the overlap.
  have hm := (wick_weighted_moments P W hW hjoint ν k hk R hR hbound k hk R hR hbound).2
  refine ⟨fun ω => ∫ a, wickExp W (k a) ω • k a ∂ν, ?_, hm.2.1,
    hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.2⟩
  filter_upwards [hm.1.prod_left_ae] with ω hi
  exact ⟨hi, rfl⟩


omit [CompleteSpace H] in
/-- Finite Gaussian conditioning of a bounded-coefficient Wick integral is
obtained by projecting its test, as in the Fubini step of BI-4.3. -/
theorem condExp_wick_weighted_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (hjoint : Measurable (fun z : H × Ω => W z.1 z.2))
    (ν : Measure A) [IsProbabilityMeasure ν] (k : A → H) (hk : Measurable k)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ a, ‖k a‖ ≤ R)
    (v : A → E) (hv : Measurable v) (S : ℝ) (hS : 0 ≤ S) (hvbound : ∀ a, ‖v a‖ ≤ S)
    (K : Submodule ℝ H) [FiniteDimensional ℝ K]
    (n : ℕ) (b : OrthonormalBasis (Fin n) ℝ K) :
    Integrable (fun p : A × Ω => wickExp W (k p.1) p.2 • v p.1) (ν.prod P) ∧
    Integrable (fun p : A × Ω => wickExp W (K.starProjection (k p.1)) p.2 • v p.1)
      (ν.prod P) ∧
    P[fun ω => ∫ a, wickExp W (k a) ω • v a ∂ν |
      gaussianCoordinateSigma W (fun i => (b i : H))] =ᵐ[P]
      fun ω => ∫ a, wickExp W (K.starProjection (k a)) ω • v a ∂ν := by
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  let mΩ := ‹MeasurableSpace Ω›
  let m := gaussianCoordinateSigma W (fun i => (b i : H))
  let : MeasurableSpace Ω := mΩ
  let km := fun a => K.starProjection (k a)
  have hkm : Measurable km := K.starProjection.continuous.measurable.comp hk
  have hmbound (a : A) : ‖km a‖ ≤ R := (K.norm_starProjection_apply_le _).trans (hbound a)
  have hf := (wick_weighted_moments P W hW hjoint ν k hk R hR hbound v hv S hS hvbound).2.1
  have hfm := (wick_weighted_moments P W hW hjoint ν km hkm R hR hmbound v hv S hS hvbound).2.1
  refine ⟨hf, hfm, ?_⟩
  let w := fun a ω => Real.exp ((∑ i, inner ℝ (b i : H) (k a) * W (b i) ω) - ‖km a‖ ^ 2 / 2)
  have hwversion (a : A) : wickExp W (km a) =ᵐ[P] w a := by
    have hp : km a = ∑ i, inner ℝ (b i : H) (k a) • (b i : H) := by
      simpa [km] using congrArg (fun x : K => (x : H))
        (b.orthogonalProjectionOnto_apply_eq_sum (k a))
    have hl := hW.sum_ae Finset.univ (fun i => inner ℝ (b i : H) (k a)) (fun i => (b i : H))
    rw [← hp] at hl
    exact hl.fun_comp (fun x => Real.exp (x - ‖km a‖ ^ 2 / 2))
  have hm : m ≤ mΩ := iSup_le fun i => (hW.1 (b i)).comap_le
  have hwmeas : Measurable[‹MeasurableSpace A›.prod m] (fun p : A × Ω => w p.1 p.2) := by
    let : MeasurableSpace Ω := m
    have hc (i : Fin n) : Measurable[m] (W (b i)) :=
      Measurable.of_comap_le (le_iSup (fun i => MeasurableSpace.comap (W (b i)) (borel ℝ)) i)
    exact ((Finset.measurable_sum _ fun i _ =>
      ((measurable_const.inner (hk.comp measurable_fst)).mul ((hc i).comp measurable_snd))).sub
      ((hkm.comp measurable_fst).norm.pow_const 2 |>.div_const 2)).exp
  have hgmeas : StronglyMeasurable[‹MeasurableSpace A›.prod m]
      (fun p : A × Ω => w p.1 p.2 • v p.1) := by
    let : MeasurableSpace Ω := m
    exact (hwmeas.smul (hv.comp measurable_fst)).stronglyMeasurable
  have hga : Measurable (fun p : A × Ω => w p.1 p.2 • v p.1) :=
    hgmeas.measurable.mono (by
      exact sup_le_sup (MeasurableSpace.comap_mono le_rfl) (MeasurableSpace.comap_mono hm)) le_rfl
  have hfmmeas : Measurable (fun p : A × Ω => wickExp W (km p.1) p.2 • v p.1) := by
    exact (((hjoint.comp ((hkm.comp measurable_fst).prodMk measurable_snd)).sub
      ((hkm.comp measurable_fst).norm.pow_const 2 |>.div_const 2)).exp).smul (hv.comp measurable_fst)
  have heq : (fun p : A × Ω => wickExp W (km p.1) p.2 • v p.1) =ᵐ[ν.prod P]
      (fun p => w p.1 p.2 • v p.1) := by
    apply (ae_prod_iff_ae_ae (measurableSet_eq_fun hfmmeas hga)).2
    exact ae_of_all _ fun a => (hwversion a).mono fun ω hω => congrArg (fun x => x • v a) hω
  have hce (a : A) : P[fun ω => wickExp W (k a) ω • v a | m] =ᵐ[P]
      fun ω => w a ω • v a := by
    have hi : Integrable (wickExp W (k a)) P := by
      simpa using (integral_wickExp_rpow_provider P W hW (k a) 1).1
    have ht := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v a)).comp_condExp_comm (m := m) hi
    have hc := (condExp_wickExp_starProjection_provider P W hW K n b (k a)).2.2.2
    exact ht.symm.trans (by
      filter_upwards [hc, hwversion a] with ω hω hω'
      exact congrArg (fun x => x • v a) (hω.trans hω'))
  have hcond := condExp_integral_of_joint_version P ν _ _ hf (hfm.congr heq) m hm hgmeas hce
  apply hcond.trans
  have hrev : ∀ᵐ p : Ω × A ∂P.prod ν,
      wickExp W (km p.2) p.1 • v p.2 = w p.2 p.1 • v p.2 :=
    (Measure.measurePreserving_swap (μ := P) (ν := ν)).quasiMeasurePreserving.ae heq
  filter_upwards [ae_ae_of_ae_prod hrev] with ω hω
  have hh : (fun a => wickExp W (km a) ω • v a) =ᵐ[ν] fun a => w a ω • v a := hω
  exact integral_congr_ae hh.symm



/-- Finite Gaussian conditioning commutes with a bounded-kernel Wick
mixture. Its projected Hilbert-vector version is exactly the projected
conditional expectation of the original vector mixture, as required for
`z_m` and `∇z_m` in BI-4.3. Guarded graphs identify all four witnesses;
`M_m` uses the projected kernel `k_m` in both its weight and vector. -/
theorem condExp_wick_mixtures_starProjection_provider
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (hjoint : Measurable (fun z : H × Ω => W z.1 z.2))
    (ν : Measure A) [IsProbabilityMeasure ν]
    (k : A → H) (hk : Measurable k)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ a, ‖k a‖ ≤ R)
    (K : Submodule ℝ H) [FiniteDimensional ℝ K]
    (n : ℕ) (b : OrthonormalBasis (Fin n) ℝ K) :
    let k_m : A → H := K.starProjection ∘ k
    ∃ (z z_m : Ω → ℝ) (M M_m : Ω → H),
      IsWickMixture P W ν k z ∧
      IsWickMixture P W ν k_m z_m ∧
      IsWickVectorMixture P W ν k M ∧
      IsWickVectorMixture P W ν k_m M_m ∧
      Integrable z P ∧ Integrable z_m P ∧
      Integrable M P ∧ Integrable M_m P ∧
      P[z | gaussianCoordinateSigma W (fun i => (b i : H))] =ᵐ[P] z_m ∧
      (fun ω => K.starProjection
        (P[M | gaussianCoordinateSigma W (fun i => (b i : H))] ω)) =ᵐ[P] M_m := by
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  let km := K.starProjection ∘ k
  have hkm : Measurable km := K.starProjection.continuous.measurable.comp hk
  have hmbound (a : A) : ‖km a‖ ≤ R := (K.norm_starProjection_apply_le _).trans (hbound a)
  -- Construct all witnesses from their integrable mixture graphs.
  obtain ⟨z, hz, hzi, _⟩ := integral_wick_mixture_and_sq_provider P W hW hjoint ν k hk R hR hbound
  obtain ⟨zm, hzm, hzmi, _⟩ := integral_wick_mixture_and_sq_provider P W hW hjoint ν km hkm R hR hmbound
  obtain ⟨M, hM, hMi, _⟩ := integral_norm_sq_wick_vector_mixture_provider P W hW hjoint ν k hk R hR hbound
  obtain ⟨Mm, hMm, hMmi, _⟩ := integral_norm_sq_wick_vector_mixture_provider P W hW hjoint ν km hkm R hR hmbound
  have ez : z =ᵐ[P] fun ω => ∫ a, wickExp W (k a) ω ∂ν := hz.mono fun _ h => h.2
  have ezm : zm =ᵐ[P] fun ω => ∫ a, wickExp W (km a) ω ∂ν := hzm.mono fun _ h => h.2
  have eM : M =ᵐ[P] fun ω => ∫ a, wickExp W (k a) ω • k a ∂ν := hM.mono fun _ h => h.2
  have eMm : Mm =ᵐ[P] fun ω => ∫ a, wickExp W (km a) ω • km a ∂ν := hMm.mono fun _ h => h.2
  refine ⟨z, zm, M, Mm, hz, hzm, hM, hMm, hzi, hzmi, hMi, hMmi, ?_, ?_⟩
  · have hc := condExp_wick_weighted_integral P W hW hjoint ν k hk R hR hbound
      (fun _ => (1 : ℝ)) measurable_const 1 zero_le_one (fun _ => by simp) K n b
    have hc := hc.2.2
    simp only [smul_eq_mul, mul_one] at hc
    exact (condExp_congr_ae ez).trans (hc.trans ezm.symm)
  · have hc := condExp_wick_weighted_integral P W hW hjoint ν k hk R hR hbound
      k hk R hR hbound K n b
    have hc := hc.2.2
    have hce := (condExp_congr_ae eM).trans hc
    have hi := (wick_weighted_moments P W hW hjoint ν km hkm R hR hmbound
      k hk R hR hbound).2.1.prod_left_ae
    -- Apply the projection to the conditional vector integral.
    filter_upwards [hce, eMm, hi] with ω hω hmω hiω
    rw [hω, hmω]
    change K.starProjection (∫ a, wickExp W (km a) ω • k a ∂ν) = _
    rw [← K.starProjection.integral_comp_comm hiω]
    simp only [map_smul]
    rfl

/-- Projecting the Gaussian coordinates cannot increase either the scalar
mixture's second moment or the projected vector mixture's second moment.
In BI-4.3 these give the bounds uniform in the projection rank, even though
projected individual overlaps need not be nonnegative. Guarded graphs
identify the original and projected scalar and vector witnesses. -/
theorem integral_sq_projected_wick_mixtures_le_provider
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (hjoint : Measurable (fun z : H × Ω => W z.1 z.2))
    (ν : Measure A) [IsProbabilityMeasure ν]
    (k : A → H) (hk : Measurable k)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ a, ‖k a‖ ≤ R)
    (K : Submodule ℝ H) [FiniteDimensional ℝ K] :
    let k_m : A → H := K.starProjection ∘ k
    ∃ (z z_m : Ω → ℝ) (M M_m : Ω → H),
      IsWickMixture P W ν k z ∧
      IsWickMixture P W ν k_m z_m ∧
      IsWickVectorMixture P W ν k M ∧
      IsWickVectorMixture P W ν k_m M_m ∧
      Integrable (fun ω => z ω ^ 2) P ∧
      Integrable (fun ω => z_m ω ^ 2) P ∧
      Integrable (fun ω => ‖M ω‖ ^ 2) P ∧
      Integrable (fun ω => ‖M_m ω‖ ^ 2) P ∧
      (∫ ω, z_m ω ^ 2 ∂P) ≤ (∫ ω, z ω ^ 2 ∂P) ∧
      (∫ ω, ‖M_m ω‖ ^ 2 ∂P) ≤ (∫ ω, ‖M ω‖ ^ 2 ∂P) := by
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  let km := K.starProjection ∘ k
  have hkm : Measurable km := K.starProjection.continuous.measurable.comp hk
  have hmbound (a : A) : ‖km a‖ ≤ R := (K.norm_starProjection_apply_le _).trans (hbound a)
  -- Use the conditional witnesses, with second moments supplied by their graphs.
  obtain ⟨z, zm, M, Mm, hz, hzm, hM, hMm, hzi, _, hMi, _, hcz, hcM⟩ :=
    condExp_wick_mixtures_starProjection_provider P W hW hjoint ν k hk R hR hbound
      K (Module.finrank ℝ K) (stdOrthonormalBasis ℝ K)
  obtain ⟨z', hz', _, _, hzs, _⟩ := integral_wick_mixture_and_sq_provider P W hW hjoint ν k hk R hR hbound
  obtain ⟨zm', hzm', _, _, hzms, _⟩ := integral_wick_mixture_and_sq_provider P W hW hjoint ν km hkm R hR hmbound
  obtain ⟨M', hM', _, _, hMs, _⟩ := integral_norm_sq_wick_vector_mixture_provider P W hW hjoint ν k hk R hR hbound
  obtain ⟨Mm', hMm', _, _, hMms, _⟩ := integral_norm_sq_wick_vector_mixture_provider P W hW hjoint ν km hkm R hR hmbound
  have ez : z' =ᵐ[P] z := by filter_upwards [hz', hz] with ω ha hb; exact ha.2.trans hb.2.symm
  have ezm : zm' =ᵐ[P] zm := by filter_upwards [hzm', hzm] with ω ha hb; exact ha.2.trans hb.2.symm
  have eM : M' =ᵐ[P] M := by filter_upwards [hM', hM] with ω ha hb; exact ha.2.trans hb.2.symm
  have eMm : Mm' =ᵐ[P] Mm := by filter_upwards [hMm', hMm] with ω ha hb; exact ha.2.trans hb.2.symm
  have hzs' : Integrable (fun ω => z ω ^ 2) P := hzs.congr (ez.fun_comp (fun x => x ^ 2))
  have hzms' : Integrable (fun ω => zm ω ^ 2) P := hzms.congr (ezm.fun_comp (fun x => x ^ 2))
  have hMs' : Integrable (fun ω => ‖M ω‖ ^ 2) P := hMs.congr (eM.fun_comp (fun x => ‖x‖ ^ 2))
  have hMms' : Integrable (fun ω => ‖Mm ω‖ ^ 2) P := hMms.congr (eMm.fun_comp (fun x => ‖x‖ ^ 2))
  refine ⟨z, zm, M, Mm, hz, hzm, hM, hMm, hzs', hzms', hMs', hMms', ?_, ?_⟩
  · -- Contract the same scalar conditional-expectation witness.
    have hzLp : MemLp z 2 P :=
      (memLp_two_iff_integrable_sq hzi.aestronglyMeasurable).2 hzs'
    exact (condExp_l2_contraction P
      (gaussianCoordinateSigma W (fun i => (stdOrthonormalBasis ℝ K i : H)))
      z zm hzLp hcz).2.2
  · -- Contract the same projected Hilbert-vector witness.
    have hMLp := (memLp_two_iff_integrable_sq_norm hMi.aestronglyMeasurable).2 hMs'
    exact (starProjection_condExp_l2_contraction P
      (gaussianCoordinateSigma W (fun i => (stdOrthonormalBasis ℝ K i : H)))
      K M Mm hMLp hcM).2.2

end BoundedKernelMixtures
end GaussianAnalysis
end
