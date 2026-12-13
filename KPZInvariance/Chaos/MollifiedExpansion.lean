module

public import KPZInvariance.Chaos.MollifiedExpansionSeries

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- The unmollified `K_n^g` supplied by K14b/K14c is in the domain of the same chaos action; [BI-6.1]. The premise only
identifies an arbitrary L² representative with the literal source kernel. Initial measurability and chronology are
conclusions, rather than assumptions about this representative. -/
theorem initialChaosKernel_mem_initialChronologicalKernelSpace_provider {Ω : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    [P.IsComplete]
    (S : Setting P)
    (n : ℕ)
    (s : ℝ)
    (T : {a : ℝ // 0 < a})
    (x : ℝ)
    (K : Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P)
    (hK :
      ∀ᵐ ω ∂P,
        ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
          ∃ hb : Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x z * initialProfile (S.B ω) 0 y),
            K ω z = initialChaosKernel n s T x (initialProfile (S.B ω) 0) (fun i => (z i).1) (fun i => (z i).2) hb) :
    K ∈ initialChronologicalKernelSpace P S.B n := by
  -- The literal endpoint integral depends measurably on the original initial path.
  let f : C(ℝ, ℝ) × (Fin n → ℝ × ℝ) → ℝ := fun q =>
    ∫ y, GreensCDRP.rhoK n s y (s + T) x q.2 * initialProfile q.1 0 y
  have hf : Measurable f := by
    have hm : Measurable (fun q : (C(ℝ, ℝ) × (Fin n → ℝ × ℝ)) × ℝ =>
        GreensCDRP.rhoK n s q.2 (s + T) x q.1.2 * initialProfile q.1.1 0 q.2) :=
      (measurable_rhoK_comp n measurable_const measurable_snd measurable_const
        measurable_const measurable_fst.snd).mul
          (((continuous_eval.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).add
            (measurable_const.mul measurable_snd)).exp)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hraw : ∀ᵐ ω ∂P, (K ω : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume] fun z => f (S.B ω, z) := by
    filter_upwards [hK] with ω hω
    filter_upwards [hω] with z hz
    obtain ⟨hb, hz⟩ := hz
    exact hz
  refine ⟨aestronglyMeasurable_of_kernel_rep P S.B n f hf K hraw, ?_⟩
  -- The heat-chain kernel vanishes outside strict chronological order.
  filter_upwards [hK] with ω hω
  filter_upwards [hω] with z hz
  intro hn
  obtain ⟨hb, hz⟩ := hz
  rw [hz]
  apply initialChaosKernel_eq_zero_of_not_chronological_provider
  intro hr
  exact hn hr.1

/-- Initial-measurable elementary tensors determine a continuous linear map; [BI-6.1]. -/
theorem lpMeas_clm_ext {Ω E F : Type*}
    (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (P : Measure Ω)
    (hm : m ≤ m₀)
    (L M : lpMeas E ℝ m 2 P →L[ℝ] F)
    (h :
      ∀ (c : E)
        (s : Set Ω)
        (hs : MeasurableSet[m] s)
        (hμ : P s < ∞)
        (hf : indicatorConstLp 2 (hm s hs) hμ.ne c ∈ lpMeas E ℝ m 2 P),
        L ⟨_, hf⟩ = M ⟨_, hf⟩) : L = M := by
  let : MeasurableSpace Ω := m₀
  let R (f : Lp E 2 P) := ∀ hf : f ∈ lpMeas E ℝ m 2 P, L ⟨f, hf⟩ = M ⟨f, hf⟩
  have hclosed : IsClosed {f : lpMeas E ℝ m 2 P | R f.1} := by
    convert isClosed_eq L.continuous M.continuous using 1
    ext f
    constructor
    · intro hf
      exact hf f.2
    · intro hf _
      exact hf
  have hall : ∀ f : Lp E 2 P, AEStronglyMeasurable[m] (f : Ω → E) P → R f := by
    apply Lp.induction_stronglyMeasurable_aux hm (by norm_num) R
    · intro c s hs hμ hf
      exact h c s hs hμ hf
    · intro f g hf hg hfm hgm _ ihf ihg hsum
      have hfm' : hf.toLp f ∈ lpMeas E ℝ m 2 P := hfm.congr hf.coeFn_toLp.symm
      have hgm' : hg.toLp g ∈ lpMeas E ℝ m 2 P := hgm.congr hg.coeFn_toLp.symm
      have he : (⟨hf.toLp f + hg.toLp g, hsum⟩ : lpMeas E ℝ m 2 P) = ⟨hf.toLp f, hfm'⟩ + ⟨hg.toLp g, hgm'⟩ := rfl
      rw [he, map_add, map_add, ihf hfm', ihg hgm']
    · exact hclosed
  apply ContinuousLinearMap.ext
  intro f
  exact hall f.1 f.2 f.2

/-- The elementary-tensor rule uniquely determines the common chaos action; [BI-6.1]. -/
theorem initialChaosAction_unique {Ω : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω)
    (B : Ω → C(ℝ, ℝ))
    (hB : Measurable B)
    (I : (n : ℕ) → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (J J' : (n : ℕ) → initialChronologicalKernelSpace P B n →L[ℝ] Lp ℝ 2 P)
    (hJ : IsInitialChaosAction P B I J)
    (hJ' : IsInitialChaosAction P B I J') : J' = J := by
  funext n
  let Q := initialChronologicalProjection P B n
  have hcomp : (J' n).comp Q = (J n).comp Q := by
    apply lpMeas_clm_ext (MeasurableSpace.comap B inferInstance) P hB.comap_le
    intro g A hA hμ hf
    let a : lpMeas ℝ ℝ (MeasurableSpace.comap B inferInstance) 2 P :=
      ⟨indicatorConstLp 2 (hB.comap_le A hA) hμ.ne 1, mem_lpMeas_indicatorConstLp hB.comap_le hA hμ.ne⟩
    let R := kernelRestriction volume _ (measurableSet_kernelChronology n)
    have hRg : ∀ᵐ z : Fin n → ℝ × ℝ ∂volume, ¬ StrictMono (fun i => (z i).1) → R g z = 0 := by
      filter_upwards [kernelRestriction_coe volume _ (measurableSet_kernelChronology n) g] with z hz hn
      exact hz.trans (Set.indicator_of_notMem hn _)
    let K := Q ⟨indicatorConstLp 2 (hB.comap_le A hA) hμ.ne g, hf⟩
    have hK : (K.1 : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) =ᵐ[P] fun ω => (a.1 : Ω → ℝ) ω • R g := by
      filter_upwards
        [initialChronologicalProjection_coe P B n ⟨_, hf⟩,
          (indicatorConstLp_coeFn (p := 2) (hs := hB.comap_le A hA) (hμs := hμ.ne) (c := g)),
          (indicatorConstLp_coeFn (p := 2) (hs := hB.comap_le A hA) (hμs := hμ.ne) (c := (1 : ℝ)))]
        with ω hproj hg ha
      rw [hproj, hg, ha]
      by_cases hω : ω ∈ A
      · simp only [Set.indicator_of_mem hω, one_smul]
        rfl
      · simp only [Set.indicator_of_notMem hω, map_zero, zero_smul]
    apply Lp.ext
    exact (hJ' n a (R g) hRg K hK).trans (hJ n a (R g) hRg K hK).symm
  apply ContinuousLinearMap.ext
  intro K
  have hh := DFunLike.congr_fun hcomp ⟨K.1, K.2.1⟩
  change (J' n) (initialChronologicalProjection P B n ⟨K.1, K.2.1⟩) =
    (J n) (initialChronologicalProjection P B n ⟨K.1, K.2.1⟩) at hh
  simpa only [initialChronologicalProjection_fix] using hh

/-- Standing independence and the accepted deterministic chronological integrals give a unique continuous linear action
on initial-measurable random kernels; [BI-6.1]. Mixed inner products and difference norms are conclusions. The same
action applies to every mollification scale and to the unmollified kernels in K14c; neither isometry nor convergence is
a premise. -/
theorem exists_initialChaosAction_provider {Ω : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    [P.IsComplete]
    (S : Setting P)
    (I : (n : ℕ) → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P S.W n (I n)) :
    ∃ J : (n : ℕ) → initialChronologicalKernelSpace P S.B n →L[ℝ] Lp ℝ 2 P,
      IsInitialChaosAction P S.B I J ∧
      (∀ J', IsInitialChaosAction P S.B I J' → J' = J) ∧
      (∀ n (F G : initialChronologicalKernelSpace P S.B n),
        inner ℝ (J n F) (J n G) = inner ℝ F.1 G.1 ∧
        ‖J n F - J n G‖ = ‖F.1 - G.1‖) ∧
      (∀ n j, n ≠ j → ∀ (F : initialChronologicalKernelSpace P S.B n)
        (G : initialChronologicalKernelSpace P S.B j), inner ℝ (J n F) (J j G) = 0) := by
  let m₀ : MeasurableSpace Ω := inferInstance
  let m₁ := MeasurableSpace.comap S.B inferInstance
  let : MeasurableSpace Ω := m₀
  let m₂ := MeasurableSpace.comap (fun ω h => S.W h ω) inferInstance
  let : MeasurableSpace Ω := m₀
  have hB : Measurable S.B := aemeasurable_iff_measurable.mp S.brownian.aemeasurable_and_zero_provider.1
  have hm₁ : m₁ ≤ m₀ := hB.comap_le
  have hm₂ : m₂ ≤ m₀ := (measurable_pi_iff.mpr S.white_noise.1).comap_le
  let : Fact (m₂ ≤ m₀) := ⟨hm₂⟩
  -- Independence supplies one isometric multiplication map for all chaos orders.
  obtain ⟨D, hD⟩ := exists_independent_kernel_multiplication m₁ m₂ P hm₁ hm₂ S.independent
  let N (n : ℕ) : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] lpMeas ℝ ℝ m₂ 2 P :=
    (I n).codRestrict (lpMeas ℝ ℝ m₂ 2 P) (fun g => multipleIntegral_aestronglyMeasurable_noise P S.W S.white_noise n (I n) (hI n) g)
  have hN (n : ℕ) (g : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) : (N n g).1 = I n g := rfl
  clear_value N
  let A (n : ℕ) := initialChronologicalLift P S.B n (N n)
  have hR (n : ℕ) (K : initialChronologicalKernelSpace P S.B n) :
      ((A n K).1 : Ω → lpMeas ℝ ℝ m₂ 2 P) =ᵐ[P] fun ω => N n (K.1 ω) :=
    initialChronologicalLift_coe P S.B n (N n) K
  let J (n : ℕ) := D.toContinuousLinearMap.comp (A n)
  have hJ : IsInitialChaosAction P S.B I J := by
    intro n a g _ K hK
    have ht : ((A n K).1 : Ω → lpMeas ℝ ℝ m₂ 2 P) =ᵐ[P] fun ω => (a.1 : Ω → ℝ) ω • N n g := by
      filter_upwards [hR n K, hK] with ω h1 h2
      rw [h1, h2, map_smul]
    change (D (A n K) : Ω → ℝ) =ᵐ[P] fun ω => (a.1 : Ω → ℝ) ω * (I n g : Ω → ℝ) ω
    have hd := hD a (N n g) (A n K) ht
    simpa only [hN] using hd
  -- The common multiplication isometry reduces every comparison to deterministic chaos.
  have hinner (n j : ℕ) (F : initialChronologicalKernelSpace P S.B n) (G : initialChronologicalKernelSpace P S.B j) :
      inner ℝ (J n F) (J j G) = ∫ ω, inner ℝ (I n (F.1 ω)) (I j (G.1 ω)) ∂P := by
    change inner ℝ (D (A n F)) (D (A j G)) = _
    have hh := (independent_kernel_inner m₂ P S.B D n j (N n) (N j) F G).2
    simpa only [hN] using hh
  have hsame (n : ℕ) (F G : initialChronologicalKernelSpace P S.B n) : inner ℝ (J n F) (J n G) = inner ℝ F.1 G.1 := by
    rw [hinner, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [F.2.2, G.2.2] with ω hF hG
    exact GreensCDRP.inner_multipleWienerIntegral_of_strictMono P S.W S.white_noise I hI n (F.1 ω) (G.1 ω) hF hG
  have hnorm (n : ℕ) (F : initialChronologicalKernelSpace P S.B n) : ‖J n F‖ = ‖F.1‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [real_inner_self_eq_norm_sq] using hsame n F F
  refine ⟨J, hJ, fun J' hJ' => initialChaosAction_unique P S.B hB I J J' hJ hJ', ?_, ?_⟩
  · intro n F G
    refine ⟨hsame n F G, ?_⟩
    simpa only [map_sub, Submodule.coe_sub] using hnorm n (F - G)
  · intro n j hnj F G
    rw [hinner]
    apply integral_eq_zero_of_ae
    filter_upwards [F.2.2, G.2.2] with ω hF hG
    exact GreensCDRP.inner_multipleWienerIntegral_eq_zero_of_ne P S.W S.white_noise I hI n j hnj (F.1 ω) (G.1 ω) hF hG

/-- The independent initial reward multiplies the chronological path series in joint L²; [BI-6.1]. -/
theorem exists_weighted_path_series {Ω ι : Type*}
    [MeasurableSpace Ω]
    [Encodable ι]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    [P.IsComplete]
    (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (I : (n : ℕ) → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P S.W n (I n))
    (J : (n : ℕ) → initialChronologicalKernelSpace P S.B n →L[ℝ] Lp ℝ 2 P)
    (hJ : IsInitialChaosAction P S.B I J)
    (hJn : ∀ n (F : initialChronologicalKernelSpace P S.B n), ‖J n F‖ = ‖F.1‖)
    (hJo :
      ∀ n j,
        n ≠ j →
          ∀ (F : initialChronologicalKernelSpace P S.B n) (G : initialChronologicalKernelSpace P S.B j),
            inner ℝ (J n F) (J j G) = 0)
    (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (s : ℝ)
    (T : ℝ≥0) :
    ∃ (G : (n : ℕ) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))
    (F : (n : ℕ) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) → initialChronologicalKernelSpace P S.B n)
    (U : ℕ → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) → Lp ℝ 2 P)
    (L : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) → Lp ℝ 2 P),
      (∀ n, Continuous (G n)) ∧
      (∀ n X, (G n X : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume] pathChronologicalKernel φ ε s T X n) ∧
      (∀ n, Continuous (F n)) ∧
      (∀ n X, U n X = J n (F n X)) ∧
      (∀ n X,
          ((F n X).1 : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) =ᵐ[P] fun ω =>
            mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) • G n X) ∧
      (∀ n, Continuous (U n)) ∧
      StronglyMeasurable L ∧
      (∀ X, (L X : Ω → ℝ) =ᵐ[P] pathWeight S b φ ε s T X) ∧
      (∀ n X,
          (U n X : Ω → ℝ) =ᵐ[P] fun ω => mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) *
            (I n (G n X) : Ω → ℝ) ω) ∧
      (∀ X, HasSum (fun n => U n X) (L X)) ∧
      (∀ n X,
          ‖U n X‖ ≤ Real.exp |X ⟨T, T.2, le_rfl⟩| * Real.sqrt (((T : ℝ) * φ.covariance ε 0) ^ n / (Nat.factorial n : ℝ))) ∧
      (∀ n X,
          ‖(F n X).1‖ ≤ Real.exp |X ⟨T, T.2, le_rfl⟩| *
            Real.sqrt (((T : ℝ) * φ.covariance ε 0) ^ n / (Nat.factorial n : ℝ))) ∧
      (∀ N X,
          ‖L X - ∑ n ∈ Finset.range (N + 1), U n X‖ ≤ Real.exp |X ⟨T, T.2, le_rfl⟩| *
            Real.sqrt (∑' j : ℕ, ((T : ℝ) * φ.covariance ε 0) ^ (N + 1 + j) / (Nat.factorial (N + 1 + j) : ℝ))) ∧
      (∀ X, (I 0 (G 0 X) : Ω → ℝ) =ᵐ[P] fun _ => 1) := by
  classical
  obtain ⟨F₀, G, E, hcont, hF₀, hG, hE, hf, hzF, hzG, hFn, hIGn, hoI, hsumIG, hsumE, hsF⟩ :=
    exists_pathWickWeight_chronological_expansion_provider P S.W S.white_noise b I hI φ ε s T
  have hcontG (n : ℕ) : Continuous (G n) := (hcont n).2
  clear hcont hF₀ hf hzF hFn hoI hsF F₀
  obtain ⟨a, ha, hrep, hab⟩ := exists_mollifiedInitialProfile_L2_family P S φ ε
  let A := fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => a (X ⟨T, T.2, le_rfl⟩)
  have hA : Continuous A := ha.comp (continuous_eval_const _)
  have hg (n : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
      ∀ᵐ z : Fin n → ℝ × ℝ ∂volume, ¬ StrictMono (fun i => (z i).1) → G n X z = 0 := by
    filter_upwards [hG n X] with z hz hn
    simp only [hz, pathChronologicalKernel, GaussianAnalysis.chronologicalTensorKernel, hn, ↓reduceIte]
  let F (n : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) : initialChronologicalKernelSpace P S.B n :=
    ⟨scalarKernelTensor P (G n X) (A X).1,
      scalarKernelTensor_mem_initialChronologicalKernelSpace P S.B n (A X) (G n X) (hg n X)⟩
  have hF (n : ℕ) : Continuous (F n) := by
    apply Continuous.subtype_mk
    exact (scalarKernelTensor P).continuous₂.comp₂ (hcontG n) (continuous_subtype_val.comp hA)
  let U (n : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) := J n (F n X)
  have hU (n : ℕ) : Continuous (U n) := (J n).continuous.comp (hF n)
  have hFr (n : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
      ((F n X).1 : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) =ᵐ[P] fun ω =>
        mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) • G n X := by
    filter_upwards [scalarKernelTensor_coe P (G n X) (A X).1, hrep (X ⟨T, T.2, le_rfl⟩)] with ω h1 h2
    exact h1.trans (congrArg (fun c => c • G n X) h2)
  have hUr (n : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) : (U n X : Ω → ℝ) =ᵐ[P] fun ω =>
        mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) * (I n (G n X) : Ω → ℝ) ω := by
    filter_upwards
      [hJ n (A X) (G n X) (hg n X) (F n X) (scalarKernelTensor_coe P (G n X) (A X).1), hrep (X ⟨T, T.2, le_rfl⟩)] with ω
      h1 h2
    exact h1.trans (congrArg (fun c => c * (I n (G n X) : Ω → ℝ) ω) h2)
  let c := fun n : ℕ => ((T : ℝ) * φ.covariance ε 0) ^ n / (Nat.factorial n : ℝ)
  have hcn : 0 ≤ (T : ℝ) * φ.covariance ε 0 := by
    rw [← (pathKernel_contractions_provider φ ε s T 0 0).2.2.2.2.1]
    exact sq_nonneg _
  have hc : Summable (fun n => Real.sqrt (c n)) := GaussianAnalysis.summable_sqrt_pow_div_factorial _ hcn
  have hGn (n : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) : ‖G n X‖ = Real.sqrt (c n) := by
    have hi :=
      GreensCDRP.inner_multipleWienerIntegral_of_strictMono P S.W S.white_noise I hI n (G n X) (G n X) (hg n X) (hg n X)
    simp only [real_inner_self_eq_norm_sq, hIGn] at hi
    change ‖G n X‖ = Real.sqrt (((T : ℝ) * φ.covariance ε 0) ^ n / (Nat.factorial n : ℝ))
    rw [hi, Real.sqrt_sq (norm_nonneg _)]
  have hUn (n : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) : ‖U n X‖ = ‖A X‖ * Real.sqrt (c n) := by
    rw [hJn, scalarKernelTensor_norm, hGn]
    rfl
  have hUb (n : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) : ‖U n X‖ ≤ Real.exp |X ⟨T, T.2, le_rfl⟩| * Real.sqrt (c n) := by
    rw [hUn]
    exact mul_le_mul_of_nonneg_right (hab _) (Real.sqrt_nonneg _)
  have hsumU (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) : Summable (fun n => ‖U n X‖) :=
    (hc.mul_left _).of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hUb n X)
  let L := fun X => ∑' n, U n X
  have hsumL (X) : HasSum (fun n => U n X) (L X) := (hsumU X).of_norm.hasSum
  have hLm : StronglyMeasurable L :=
    stronglyMeasurable_of_tendsto atTop (fun N => (continuous_finsetSum _ (fun n _ => hU n)).stronglyMeasurable)
      (tendsto_pi_nhds.mpr fun X => by simpa only [Finset.sum_apply] using (hsumL X).tendsto_sum_nat)
  have hLr (X) : (L X : Ω → ℝ) =ᵐ[P] pathWeight S b φ ε s T X := by
    have hw :=
      L2_hasSum_weighted_coe P (fun n => I n (G n X)) (fun n => U n X) (E X) (L X)
        (fun ω => mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩)) (hsumIG X) (hsumU X) (hsumE X) (hsumL X)
        (fun n => hUr n X)
    filter_upwards [hw, hE X] with ω h1 h2
    rw [h1, h2, pathWeight, mollifiedInitialProfile, mul_comm]
  have hUF (n X) : U n X = J n (F n X) := rfl
  have hFb (n X) : ‖(F n X).1‖ ≤ Real.exp |X ⟨T, T.2, le_rfl⟩| * Real.sqrt (c n) := by
    rw [← hJn, ← hUF]
    exact hUb n X
  have horth (X) (n j : ℕ) (hnj : n ≠ j) : inner ℝ (U n X) (U j X) = 0 := hJo n j hnj _ _
  have hAb (X) : ‖A X‖ ≤ Real.exp |X ⟨T, T.2, le_rfl⟩| := hab _
  clear_value F U A L
  refine ⟨G, F, U, L, hcontG, hG, hF, hUF, hFr, hU, hLm, hLr, hUr, hsumL, hUb, hFb, ?_, hzG⟩
  intro N X
  rw
    [orthogonal_factorial_tail_norm (fun n => U n X) (L X) ‖A X‖ ((T : ℝ) * φ.covariance ε 0) (norm_nonneg _) hcn
        (hsumL X) (horth X) (fun n => hUn n X) N]
  exact mul_le_mul_of_nonneg_right (hAb X) (Real.sqrt_nonneg _)

/-- The reference endpoint reward gives the initial heat average, including its integrability; [BI-6.1]. -/
theorem initialHeatAverage_eq_path_integral {Ω : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    (S : Setting P)
    (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (ν : StandardWienerLaw)
    (s : ℝ)
    (T : ℝ≥0)
    (hT : 0 < T)
    (x : ℝ)
    (Q₀ : Lp ℝ 2 P)
    (hQ0 :
      ∀ᵐ ω ∂P,
        Integrable (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩))
          (referencePathLaw ν T x) ∧
      Q₀ ω = ∫ X, mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) ∂referencePathLaw ν T x) :
    ∀ᵐ ω ∂P,
      ∃ hb : Integrable (fun y => GreensCDRP.heat (T : ℝ) (x - y) * mollifiedInitialProfile φ ε (S.B ω) y),
        Q₀ ω = initialHeatAverage ⟨T, hT⟩ (mollifiedInitialProfile φ ε (S.B ω)) x hb := by
  filter_upwards [hQ0, brownian_ae_linear_envelope_provider P S] with ω hω hbrown
  let r₀ : Fin 0 → ℝ := Fin.elim0
  let z₀ : Fin 0 → ℝ := Fin.elim0
  have hpc (X) : pathChronologicalKernel φ ε s T X 0 (fun i => (r₀ i, z₀ i)) = 1 :=
    by
      simp only
        [pathChronologicalKernel, GaussianAnalysis.chronologicalTensorKernel,
          show StrictMono (fun i : Fin 0 => (r₀ i, z₀ i).1) from fun i => Fin.elim0 i, ↓reduceIte, Fin.prod_univ_zero]
  let hb := fun u => mollifiedInitialProfile_endpoint_integrable φ ε (S.B ω) hbrown 0 s ⟨T, hT⟩ x r₀ u
  have hi : Integrable (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
      mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) *
        pathChronologicalKernel φ ε s T X 0 (fun i => (r₀ i, z₀ i)))
          (referencePathLaw ν T x) := by
    simpa only [hpc, mul_one] using hω.1
  obtain ⟨hc, hcoeff⟩ :=
    integral_pathChronologicalKernel φ ε ν 0 s T hT x r₀ z₀ (mollifiedInitialProfile φ ε (S.B ω))
      (mollifiedHeight_smooth_provider φ ε (S.B ω)).2.1.continuous.rexp.measurable (fun y => (Real.exp_pos _).le) hb hi
  obtain ⟨hheat, hheat_eq⟩ :=
    mollifiedInitialChaosKernel_zero_provider φ ε s ⟨T, hT⟩ x (mollifiedInitialProfile φ ε (S.B ω)) r₀ z₀ hb hc
  simp only [hpc, mul_one] at hcoeff
  exact ⟨hheat, hω.2.trans (hcoeff.trans hheat_eq)⟩

/-- The fixed-scale partition is the integrated chronological chaos series, with its convolution coefficients; [BI-6.1].
-/
-- The erased type ascription references the approved domain binder without changing the statement.
theorem exists_mollifiedPartition_chronological_expansion_provider {Ω ι : Type*}
    [MeasurableSpace Ω]
    [Encodable ι]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    [P.IsComplete]
    (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (I : (n : ℕ) → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P S.W n (I n))
    (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (hε : ε.1 ≤ 1)
    (s : ℝ)
    (T : ℝ≥0)
    (hT : 0 < T)
    (ν : StandardWienerLaw)
    (x : ℝ) :
    ∃ (G : (n : ℕ) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) →
        Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))
      (U : ℕ → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) → Lp ℝ 2 P)
      (L : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) → Lp ℝ 2 P)
      (K : (n : ℕ) → Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P)
      (Q : ℕ → Lp ℝ 2 P) (Z : Lp ℝ 2 P),
      (∀ n, Continuous (G n)) ∧
      (∀ n X, (G n X : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume]
        pathChronologicalKernel φ ε s T X n) ∧
      (∀ X, (L X : Ω → ℝ) =ᵐ[P] pathWeight S b φ ε s T X) ∧
      (∀ n X, (U n X : Ω → ℝ) =ᵐ[P] fun ω =>
        mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) *
          (I n (G n X) : Ω → ℝ) ω) ∧
      (∀ X, HasSum (fun n => U n X) (L X)) ∧
      (∀ n X, ‖U n X‖ ≤ Real.exp |X ⟨T, T.2, le_rfl⟩| *
        Real.sqrt (((T : ℝ) * φ.covariance ε 0) ^ n / (Nat.factorial n : ℝ))) ∧
      Integrable (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
        Real.exp |X ⟨T, T.2, le_rfl⟩|) (referencePathLaw ν T x) ∧
      Integrable L (referencePathLaw ν T x) ∧
      (∀ n, Integrable (U n) (referencePathLaw ν T x)) ∧
      Z = (∫ X, L X ∂referencePathLaw ν T x) ∧
      (∀ n, Q n = ∫ X, U n X ∂referencePathLaw ν T x) ∧
      (∀ n, ∀ᵐ ω ∂P,
        Integrable (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
          mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) • G n X)
          (referencePathLaw ν T x) ∧
        (K n : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) ω =
          ∫ X, mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) • G n X
            ∂referencePathLaw ν T x) ∧
      (∀ n, ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
        ∃ hb : ∀ u : Fin n → ℝ, Integrable (fun y =>
          GreensCDRP.rhoK n s y (s + T) x (fun i => ((z i).1, u i)) *
            mollifiedInitialProfile φ ε (S.B ω) y),
        ∃ hc : Integrable (fun u : Fin n → ℝ =>
          initialChaosKernel n s ⟨T, hT⟩ x (mollifiedInitialProfile φ ε (S.B ω))
            (fun i => (z i).1) u (hb u) * ∏ i, φ.rescale ε (u i - (z i).2)),
        ((K n : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) ω :
          (Fin n → ℝ × ℝ) → ℝ) z =
          mollifiedInitialChaosKernel φ ε n s ⟨T, hT⟩ x
            (mollifiedInitialProfile φ ε (S.B ω))
            (fun i => (z i).1) (fun i => (z i).2) hb hc) ∧
      (∀ n, ∃ hK : K n ∈ initialChronologicalKernelSpace P S.B n,
        ∀ J, IsInitialChaosAction P S.B I J → Q n = J n ⟨K n, hK⟩) ∧
      (∀ n, ‖Q n‖ ^ 2 = ‖K n‖ ^ 2) ∧
      (∀ n j, n ≠ j → inner ℝ (Q n) (Q j) = 0) ∧
      (∀ᵐ ω ∂P,
        ∃ hb : Integrable (fun y => GreensCDRP.heat (T : ℝ) (x - y) *
          mollifiedInitialProfile φ ε (S.B ω) y),
        (Q 0 : Ω → ℝ) ω =
          initialHeatAverage ⟨T, hT⟩ (mollifiedInitialProfile φ ε (S.B ω)) x hb) ∧
      (∀ᵐ ω ∂P,
        ω ∈ polymerDomain S b φ ε s T ν x ∧
        Integrable (fun X => pathWeight S b φ ε s T X ω) (referencePathLaw ν T x) ∧
        (Z : Ω → ℝ) ω = ∫ X, pathWeight S b φ ε s T X ω ∂referencePathLaw ν T x) ∧
      (∀ᵐ ω ∂P, ∀ hω : ω ∈ polymerDomain S b φ ε s T ν x,
        ((Z : Ω → ℝ) ω = (mollifiedPartition S b φ ε s T ν x ω).toReal : let _ := hω; Prop)) ∧
      Summable (fun n => ‖Q n‖) ∧
      HasSum Q Z ∧
      (∀ N : ℕ, ‖Z - ∑ n ∈ Finset.range (N + 1), Q n‖ ≤
        (∫ X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ),
          Real.exp |X ⟨T, T.2, le_rfl⟩| ∂referencePathLaw ν T x) *
            Real.sqrt (∑' j : ℕ, ((T : ℝ) * φ.covariance ε 0) ^ (N + 1 + j) /
              (Nat.factorial (N + 1 + j) : ℝ))) := by
  classical
  have _ := hε
  have hB : Measurable S.B := aemeasurable_iff_measurable.mp S.brownian.aemeasurable_and_zero_provider.1
  obtain ⟨J, hJ, hunique, hsame, horth⟩ := exists_initialChaosAction_provider P S I hI
  have hJn (n : ℕ) (F : initialChronologicalKernelSpace P S.B n) : ‖J n F‖ = ‖F.1‖ :=
    by
      simpa only [map_zero, Submodule.coe_zero, sub_zero] using (hsame n F 0).2
  -- Multiply the deterministic path expansion by the matched initial reward.
  obtain ⟨G, F, U, L, hGc, hGr, hFc, hUF, hFr, hUc, _hLm, hLr, hUr, hsumL, hUb, hFb, htail, hzero⟩ :=
    exists_weighted_path_series P S b I hI J hJ hJn horth φ ε s T
  let R := referencePathLaw ν T x
  have : IsProbabilityMeasure R := by
    dsimp [R, referencePathLaw]
    infer_instance
  have henv := referencePathLaw_exp_endpoint_integrable ν T x
  have hcvar : 0 ≤ (T : ℝ) * φ.covariance ε 0 := by
    rw [← (pathKernel_contractions_provider φ ε s T 0 0).2.2.2.2.1]
    exact sq_nonneg _
  have hc :
      Summable (fun n : ℕ => Real.sqrt (((T : ℝ) * φ.covariance ε 0) ^ n / (Nat.factorial n : ℝ))) :=
    GaussianAnalysis.summable_sqrt_pow_div_factorial _ hcvar
  -- The common envelope permits Bochner integration of the series and each kernel.
  obtain ⟨K, hKmem, Q, Z, hLi, hUi, hFi, hKsub, hKouter, hQact, hQdef, hZdef, hQsum', hQseries'⟩ :=
    exists_integrated_initialChaos_series R P S.B hB J F U L (fun X => Real.exp |X ⟨T, T.2, le_rfl⟩|)
      (fun n => Real.sqrt (((T : ℝ) * φ.covariance ε 0) ^ n / (Nat.factorial n : ℝ)))
      (fun n => (hFc n).aestronglyMeasurable) (fun n => (hUc n).aestronglyMeasurable) henv hc hFb hUb hUF hsumL
  obtain ⟨haction, hnorm, horthQ⟩ := initialChaosAction_kernel_comparisons P S.B I J hunique hJn horth K hKmem Q hQact
  -- The Bochner kernel integral has initial-environment sections.
  let a : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × Ω → ℝ := fun p =>
    mollifiedInitialProfile φ ε (S.B p.2) (p.1 ⟨T, T.2, le_rfl⟩)
  have ham : Measurable a :=
    ((mollifiedHeight_joint_measurable φ ε).comp
        ((hB.comp measurable_snd).prodMk
            ((ContinuousMap.measurable_eval (⟨T, T.2, le_rfl⟩ : Set.Icc (0 : ℝ) (T : ℝ))).comp measurable_fst))).exp
  have hsections (n : ℕ) :=
    integral_initialChronologicalKernel_section_pair R P S.B hB n (F n) (hFi n) (G n) (hGc n).stronglyMeasurable
      (fun p => pathChronologicalKernel φ ε s T p.1 n p.2)
      (measurable_pathChronologicalKernel φ ε s T n).stronglyMeasurable (hGr n) a ham.stronglyMeasurable (hFr n) (K n)
      (hKsub n) (hKouter n)
  have hKsec (n : ℕ) := (hsections n).1
  have hKscalar (n : ℕ) := (hsections n).2
  have hcoef (n : ℕ) := initialKernel_path_coefficient P S φ ε ν n s T hT x (K n) (hKscalar n)
  -- Order zero integrates the initial reward, and the empty convolution is the heat average.
  have hu0 (X) : (U 0 X : Ω → ℝ) =ᵐ[P] fun ω =>
      mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) := by
    filter_upwards [hUr 0 X, hzero X] with ω hu hz
    simpa only [hz, mul_one] using hu
  have hQ0 := GaussianAnalysis.integral_l2_coeFn R P (U 0) a (hUi 0) ham.stronglyMeasurable hu0
  rw [← hQdef 0] at hQ0
  have horder0 := initialHeatAverage_eq_path_integral P S φ ε ν s T hT x (Q 0) hQ0
  have hdomain := pathWeight_L2_integral_domain P S b φ ε s T ν x L hLi hLr Z hZdef
  -- Minkowski integrates the path-independent squared-variance remainder bound.
  have htailQ (N : ℕ) :
      ‖Z - ∑ n ∈ Finset.range (N + 1), Q n‖ ≤ (∫ X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ), Real.exp |X ⟨T, T.2, le_rfl⟩| ∂R) *
        Real.sqrt (∑' j : ℕ, ((T : ℝ) * φ.covariance ε 0) ^ (N + 1 + j) / (Nat.factorial (N + 1 + j) : ℝ)) := by
    rw [hZdef]
    simp_rw [hQdef]
    exact integral_series_tail_bound R U L _ _ hLi hUi henv htail N
  exact ⟨G, U, L, K, Q, Z, hGc, hGr, hLr, hUr, hsumL, hUb, henv, hLi, hUi, hZdef, hQdef, hKsec, hcoef, haction, hnorm,
      horthQ, horder0, hdomain.1, hdomain.2, hQsum', hQseries', htailQ⟩

end KPZInvariance
end
