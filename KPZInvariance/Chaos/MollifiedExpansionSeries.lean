module

public import KPZInvariance.Chaos.MollifiedExpansionAux

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- Endpoint exponential envelopes are integrable under the reference Wiener law; [BI-6.1]. -/
theorem referencePathLaw_exp_endpoint_integrable (ν : StandardWienerLaw)
    (T : ℝ≥0)
    (x : ℝ) : Integrable (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => Real.exp |X ⟨T, T.2, le_rfl⟩|) (referencePathLaw ν T x) := by
  have hg : Integrable (fun y : ℝ => Real.exp |y|) (gaussianReal x T) := by
    have hp := integrable_exp_mul_gaussianReal (μ := x) (v := T) 1
    have hn := integrable_exp_mul_gaussianReal (μ := x) (v := T) (-1)
    apply (hp.add hn).mono' (continuous_abs.rexp.aestronglyMeasurable)
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    by_cases hy : 0 ≤ y
    · simp only [abs_of_nonneg hy, one_mul, neg_one_mul]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · simp only [abs_of_neg (lt_of_not_ge hy), one_mul, neg_one_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hend : MeasurePreserving (fun w : C(ℝ≥0, ℝ) => x + w T) ν.1.toMeasure (gaussianReal x T) :=
    ⟨measurable_const.add (ContinuousMap.measurable_eval T), by
      simpa only [zero_add] using (gaussianReal_const_add (ν.2.hasLaw_eval T) x).map_eq⟩
  have hs : MeasurePreserving (PathLaws.brownianSegment T x) ν.1.toMeasure (referencePathLaw ν T x) :=
    ⟨PathLaws.measurable_segment T x, rfl⟩
  apply (hs.integrable_comp
        (((continuous_eval_const (⟨T, T.2, le_rfl⟩ : Set.Icc (0 : ℝ) (T : ℝ))).abs.rexp.aestronglyMeasurable))).mp
  exact hend.integrable_comp_of_integrable hg

/-- The matched initial exponentials form a continuous initial-measurable L² family; [BI-6.1]. -/
theorem exists_mollifiedInitialProfile_L2_family {Ω : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    [P.IsComplete]
    (S : Setting P)
    (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) :
    ∃ a : ℝ → lpMeas ℝ ℝ (MeasurableSpace.comap S.B inferInstance) 2 P,
      Continuous a ∧
      (∀ y, ((a y).1 : Ω → ℝ) =ᵐ[P] fun ω => mollifiedInitialProfile φ ε (S.B ω) y) ∧
      (∀ y, ‖a y‖ ≤ Real.exp |y|) := by
  obtain ⟨ζ, hζ, _⟩ :=
    GaussianAnalysis.exists_brownian_interval_linearIsometry_provider P S.B S.brownian.1 S.brownian.2.1 S.brownian.2.2
  let W := fun h => (ζ h : Ω → ℝ)
  have hW : GaussianAnalysis.IsIsonormalProcess P W := hζ.2.2.1
  let E := fun y => gaussianExpL2 P W hW (φ.intervalTest ε y)
  have he (y : ℝ) : (E y : Ω → ℝ) =ᵐ[P] fun ω => mollifiedInitialProfile φ ε (S.B ω) y := by
    filter_upwards
      [gaussianExpL2_coe P W hW (φ.intervalTest ε y), (mollified_initial_realization_provider P S ζ hζ.2.1 φ ε y).1]
      with ω h1 h2
    exact h1.trans (congrArg Real.exp h2.symm)
  have hm (y : ℝ) : E y ∈ lpMeas ℝ ℝ (MeasurableSpace.comap S.B inferInstance) 2 P := by
    apply AEStronglyMeasurable.congr _ (Filter.EventuallyEq.symm (he y))
    apply Measurable.aestronglyMeasurable
    exact
      (((mollifiedHeight_joint_measurable φ ε).comp ((measurable_iff_comap_le.mpr le_rfl).prodMk measurable_const)).exp)
  let a := fun y => (⟨E y, hm y⟩ : lpMeas ℝ ℝ (MeasurableSpace.comap S.B inferInstance) 2 P)
  refine ⟨a, ?_, he, ?_⟩
  · apply Continuous.subtype_mk
    exact (continuous_gaussianExpL2 P W hW).comp (φ.intervalTest_properties_provider ε).1.continuous
  · intro y
    change ‖E y‖ ≤ _
    rw [gaussianExpL2_norm]
    exact Real.exp_le_exp.mpr ((φ.intervalTest_properties_provider ε).2.2.1 y)

/-- Absolute L² summability lets scalar multiplication pass through an almost-everywhere series; [BI-6.1]. -/
theorem L2_hasSum_weighted_coe {Ω : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω)
    (f u : ℕ → Lp ℝ 2 P)
    (e l : Lp ℝ 2 P)
    (a : Ω → ℝ)
    (hf : Summable (fun n => ‖f n‖))
    (hu : Summable (fun n => ‖u n‖))
    (he : HasSum f e)
    (hl : HasSum u l)
    (hrep : ∀ n, (u n : Ω → ℝ) =ᵐ[P] fun ω => a ω * (f n : Ω → ℝ) ω) : (l : Ω → ℝ) =ᵐ[P] fun ω => a ω * e ω := by
  have hfe : ∑' n, ‖f n‖ₑ ≠ ∞ := by exact tsum_enorm_ne_top_iff_summable_norm.mpr hf
  have hue : ∑' n, ‖u n‖ₑ ≠ ∞ := by exact tsum_enorm_ne_top_iff_summable_norm.mpr hu
  have hfs := Lp.hasSum_coeFn_tsum hfe
  have hus := Lp.hasSum_coeFn_tsum hue
  rw [he.tsum_eq] at hfs
  rw [hl.tsum_eq] at hus
  filter_upwards [hfs, hus, ae_all_iff.mpr hrep] with ω hfs hus hrep
  exact hus.unique ((hfs.mul_left (a ω)).congr_fun hrep)

section OrthogonalSeries
variable {E : Type*}
variable [NormedAddCommGroup E]
variable [InnerProductSpace ℝ E]
variable (v : ℕ → E)
variable (l : E)

/-- Pythagoras passes to an absolutely convergent orthogonal series; [BI-6.1]. -/
theorem orthogonal_hasSum_norm_sq (c : ℝ)
    (hs : HasSum v l)
    (ho : ∀ n j, n ≠ j → inner ℝ (v n) (v j) = 0)
    (hc : HasSum (fun n => ‖v n‖ ^ 2) c) : ‖l‖ ^ 2 = c := by
  have hn (N : ℕ) : ‖∑ n ∈ Finset.range N, v n‖ ^ 2 = ∑ n ∈ Finset.range N, ‖v n‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro n hn
    rw [inner_sum, Finset.sum_eq_single n]
    · exact real_inner_self_eq_norm_sq _
    · exact fun j _ hjn => ho n j hjn.symm
    · exact fun hh => (hh hn).elim
  exact tendsto_nhds_unique ((hs.tendsto_sum_nat.norm.pow 2).congr' (Eventually.of_forall hn)) hc.tendsto_sum_nat

/-- The remainder of an orthogonal series has its squared-norm tail; [BI-6.1]. -/
theorem orthogonal_series_tail_sq (hs : HasSum v l)
    (ho : ∀ n j, n ≠ j → inner ℝ (v n) (v j) = 0)
    (hc : Summable (fun n => ‖v n‖ ^ 2))
    (N : ℕ) : ‖l - ∑ n ∈ Finset.range N, v n‖ ^ 2 = ∑' j : ℕ, ‖v (N + j)‖ ^ 2 := by
  have hl := orthogonal_hasSum_norm_sq v l (∑' n, ‖v n‖ ^ 2) hs ho hc.hasSum
  rw
    [GaussianAnalysis.norm_sq_sub_sum_of_orthogonal l v ho
        (GaussianAnalysis.inner_sum_eq_norm_sq_of_orthogonal l v hs ho) N,
      hl]
  have hsplit := hc.sum_add_tsum_nat_add N
  have heq : (∑' i, ‖v (i + N)‖ ^ 2) = ∑' i, ‖v (N + i)‖ ^ 2 := tsum_congr fun i => by rw [Nat.add_comm i N]
  rw [heq] at hsplit
  exact eq_sub_of_add_eq' hsplit |>.symm

/-- Factorial variances give the norm of every orthogonal-series remainder; [BI-6.1]. -/
theorem orthogonal_factorial_tail_norm (a d : ℝ)
    (ha : 0 ≤ a)
    (hd : 0 ≤ d)
    (hs : HasSum v l)
    (ho : ∀ n j, n ≠ j → inner ℝ (v n) (v j) = 0)
    (hn : ∀ n, ‖v n‖ = a * Real.sqrt (d ^ n / (Nat.factorial n : ℝ)))
    (N : ℕ) : ‖l - ∑ n ∈ Finset.range (N + 1), v n‖ = a * Real.sqrt (∑' j : ℕ, d ^ (N + 1 + j) / (Nat.factorial (N + 1 + j) : ℝ)) := by
  have hc : Summable (fun n : ℕ => d ^ n / (Nat.factorial n : ℝ)) := (NormedSpace.expSeries_div_hasSum_exp d).summable
  have hsq (n : ℕ) : ‖v n‖ ^ 2 = a ^ 2 * (d ^ n / (Nat.factorial n : ℝ)) :=
    by
      rw [hn, mul_pow, Real.sq_sqrt (div_nonneg (pow_nonneg hd _) (Nat.cast_nonneg _))]
  have hcs : Summable (fun n => ‖v n‖ ^ 2) := by simpa only [hsq] using hc.mul_left (a ^ 2)
  rw [← Real.sqrt_sq (norm_nonneg _), orthogonal_series_tail_sq v l hs ho hcs (N + 1)]
  simp_rw [hsq]
  rw [tsum_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

end OrthogonalSeries

section ScalarSeriesIntegrals
variable {A E : Type*}
variable [MeasurableSpace A]
variable [NormedAddCommGroup E]
variable [NormedSpace ℝ E]

/-- A common integrable scalar envelope allows integration of an absolutely summable series; [BI-6.1]. -/
theorem integrable_hasSum_of_scalar_bound [CompleteSpace E]
    (μ : Measure A)
    (v : ℕ → A → E)
    (l : A → E)
    (a : A → ℝ)
    (c : ℕ → ℝ)
    (hv : ∀ n, AEStronglyMeasurable (v n) μ)
    (ha : Integrable a μ)
    (hc : Summable c)
    (hb : ∀ n z, ‖v n z‖ ≤ a z * c n)
    (hs : ∀ z, HasSum (fun n => v n z) (l z)) :
    Integrable l μ ∧
    (∀ n, Integrable (v n) μ) ∧
    Summable (fun n => ‖∫ z, v n z ∂μ‖) ∧
    HasSum (fun n => ∫ z, v n z ∂μ) (∫ z, l z ∂μ) := by
  have hsm : AEStronglyMeasurable l μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => Finset.aestronglyMeasurable_sum (Finset.range N) (fun n _ => hv n))
      (Eventually.of_forall fun z => by simpa only [Finset.sum_apply] using (hs z).tendsto_sum_nat)
  have hsum (z : A) : Summable (fun n => ‖v n z‖) :=
    (hc.mul_left (a z)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n z)
  have hlb (z : A) : ‖l z‖ ≤ a z * ∑' n, c n := by
    rw [← (hs z).tsum_eq]
    exact (norm_tsum_le_tsum_norm (hsum z)).trans
      ((hsum z).tsum_le_tsum (fun n => hb n z) (hc.mul_left (a z)) |>.trans_eq tsum_mul_left)
  have hli : Integrable l μ := (ha.mul_const _).mono' hsm (Eventually.of_forall hlb)
  have hvi (n : ℕ) : Integrable (v n) μ := (ha.mul_const _).mono' (hv n) (Eventually.of_forall (hb n))
  have hn (n : ℕ) : ‖∫ z, v n z ∂μ‖ ≤ (∫ z, a z ∂μ) * c n := by
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_mul_const]
    exact integral_mono (hvi n).norm (ha.mul_const _) (hb n)
  refine ⟨hli, hvi, (hc.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hn, ?_⟩
  apply hasSum_integral_of_dominated_convergence (fun n z => a z * c n) hv (fun n => Eventually.of_forall (hb n))
    (Eventually.of_forall fun z => hc.mul_left (a z))
  · simpa only [tsum_mul_left] using ha.mul_const (∑' n, c n)
  · exact Eventually.of_forall hs

/-- Minkowski integrates a common pointwise remainder bound for a Bochner series; [BI-6.1]. -/
theorem integral_series_tail_bound [CompleteSpace E]
    (μ : Measure A)
    (U : ℕ → A → E)
    (L : A → E)
    (a : A → ℝ)
    (c : ℕ → ℝ)
    (hL : Integrable L μ)
    (hU : ∀ n, Integrable (U n) μ)
    (ha : Integrable a μ)
    (hb : ∀ N z, ‖L z - ∑ n ∈ Finset.range (N + 1), U n z‖ ≤ a z * c N) :
    ∀ N, ‖(∫ z, L z ∂μ) - ∑ n ∈ Finset.range (N + 1), ∫ z, U n z ∂μ‖ ≤ (∫ z, a z ∂μ) * c N := by
  intro N
  have hsum : Integrable (fun z => ∑ n ∈ Finset.range (N + 1), U n z) μ := integrable_finsetSum _ (fun n _ => hU n)
  rw [← integral_finsetSum _ (fun n _ => hU n), ← integral_sub hL hsum]
  exact (norm_integral_le_of_norm_le (ha.mul_const (c N)) (Eventually.of_forall (hb N))).trans_eq
    (integral_mul_const _ _)

end ScalarSeriesIntegrals

/-- An everywhere positive integrable density has positive finite mass; [BI-6.1]. -/
theorem lintegral_ofReal_positive_finite {A : Type*}
    [MeasurableSpace A]
    (μ : Measure A)
    [IsProbabilityMeasure μ]
    (f : A → ℝ)
    (hf : Measurable f)
    (hi : Integrable f μ)
    (hp : ∀ a, 0 < f a) :
    0 < (∫⁻ a, ENNReal.ofReal (f a) ∂μ) ∧
    (∫⁻ a, ENNReal.ofReal (f a) ∂μ) < ∞ := by
  constructor
  · apply pos_iff_ne_zero.mpr
    intro he
    have hz := (lintegral_eq_zero_iff' hf.ennreal_ofReal.aemeasurable).mp he
    obtain ⟨a, ha⟩ := hz.exists
    exact (ENNReal.ofReal_pos.mpr (hp a)).ne' ha
  · exact lt_top_iff_ne_top.mpr
      ((lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (Eventually.of_forall fun a => (hp a).le)).mpr
          hi)

/-- An integrable L² path-weight family gives the positive finite partition and its actual real integral; [BI-6.1]. -/
theorem pathWeight_L2_integral_domain {Ω ι : Type*}
    [MeasurableSpace Ω]
    [Encodable ι]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    [P.IsComplete]
    (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (s : ℝ)
    (T : ℝ≥0)
    (ν : StandardWienerLaw)
    (x : ℝ)
    (L : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) → Lp ℝ 2 P)
    (hL : Integrable L (referencePathLaw ν T x))
    (hr : ∀ X, (L X : Ω → ℝ) =ᵐ[P] pathWeight S b φ ε s T X)
    (Z : Lp ℝ 2 P)
    (hZ : Z = ∫ X, L X ∂referencePathLaw ν T x) :
    (∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
      Integrable (fun X => pathWeight S b φ ε s T X ω) (referencePathLaw ν T x) ∧
      (Z : Ω → ℝ) ω = ∫ X, pathWeight S b φ ε s T X ω ∂referencePathLaw ν T x) ∧
    (∀ᵐ ω ∂P, ∀ _hω : ω ∈ polymerDomain S b φ ε s T ν x, (Z : Ω → ℝ) ω = (mollifiedPartition S b φ ε s T ν x ω).toReal) := by
  let R := referencePathLaw ν T x
  have : IsProbabilityMeasure R := by
    dsimp [R, referencePathLaw]
    infer_instance
  let H : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × Ω → ℝ := fun p => pathWeight S b φ ε s T p.1 p.2
  have hm : Measurable H := (pathWeight_joint_provider P S b φ ε s T).2.2.2.1
  have hp (X) (ω) : 0 < H (X, ω) := ((pathWeight_joint_provider P S b φ ε s T).2.2.2.2 X ω).2.1
  have heH (X) (ω) : H (X, ω) = pathWeight S b φ ε s T X ω := rfl
  have hrH (X) : (L X : Ω → ℝ) =ᵐ[P] fun ω => H (X, ω) := hr X
  clear_value H
  have hz := GaussianAnalysis.integral_l2_coeFn R P L H hL hm.stronglyMeasurable hrH
  rw [← hZ] at hz
  have hfirst :
      ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
      Integrable (fun X => pathWeight S b φ ε s T X ω) R ∧
      Z ω = ∫ X, pathWeight S b φ ε s T X ω ∂R := by
    filter_upwards [hz] with ω hω
    have hfinite :=
      lintegral_ofReal_positive_finite R (fun X => H (X, ω)) (hm.comp measurable_prodMk_right) hω.1 (fun X => hp X ω)
    have hdom : ω ∈ polymerDomain S b φ ε s T ν x := by
      change 0 < (∫⁻ X, ENNReal.ofReal (pathWeight S b φ ε s T X ω) ∂R) ∧
      (∫⁻ X, ENNReal.ofReal (pathWeight S b φ ε s T X ω) ∂R) < ∞
      simpa only [heH] using hfinite
    refine ⟨hdom, ?_, ?_⟩
    · simpa only [heH] using hω.1
    · simpa only [heH] using hω.2
  refine ⟨hfirst, ?_⟩
  filter_upwards [hfirst] with ω hω hdom
  exact hω.2.2.trans (polymerLaw_probability_provider P S b φ ε s T ν x ⟨ω, hdom⟩).2.1

/-- Fubini evaluates a Bochner integral of scalar-weighted L² kernels in both environment and kernel coordinates; [BI-6.1]. -/
theorem integral_L2_kernel_sections {A Ω Ξ : Type*}
    [MeasurableSpace A]
    [MeasurableSpace Ω]
    [MeasurableSpace Ξ]
    (μ : Measure A)
    [SigmaFinite μ]
    (P : Measure Ω)
    [SigmaFinite P]
    (ρ : Measure Ξ)
    [SigmaFinite ρ]
    (F : A → Lp (Lp ℝ 2 ρ) 2 P)
    (hF : Integrable F μ)
    (G : A → Lp ℝ 2 ρ)
    (g : A × Ξ → ℝ)
    (hg : StronglyMeasurable g)
    (hG : ∀ z, (G z : Ξ → ℝ) =ᵐ[ρ] fun q => g (z, q))
    (a : A × Ω → ℝ)
    (ha : StronglyMeasurable a)
    (hr : ∀ z, (F z : Ω → Lp ℝ 2 ρ) =ᵐ[P] fun ω => a (z, ω) • G z) :
    ∀ᵐ ω ∂P, ∀ᵐ q ∂ρ, Integrable (fun z => a (z, ω) * g (z, q)) μ ∧
    ((∫ z, F z ∂μ : Lp (Lp ℝ 2 ρ) 2 P) ω : Ξ → ℝ) q = ∫ z, a (z, ω) * g (z, q) ∂μ := by
  obtain ⟨V, hV⟩ := exists_l2_uncurry_isometry P ρ
  let H : A × (Ω × Ξ) → ℝ := fun p => a (p.1, p.2.1) * g (p.1, p.2.2)
  have hm : StronglyMeasurable H :=
    (ha.comp_measurable (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hg.comp_measurable (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hVF (z : A) : (V (F z) : Ω × Ξ → ℝ) =ᵐ[P.prod ρ] fun p => H (z, p) := by
    apply (Measure.ae_prod_iff_ae_ae
          (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
              (hm.comp_measurable measurable_prodMk_left).measurable)).mpr
    filter_upwards [hV (F z), hr z] with ω hv hf
    rw [hf] at hv
    filter_upwards [hv, Lp.coeFn_smul (a (z, ω)) (G z), hG z] with q hv hs hg
    rw [Pi.smul_apply, smul_eq_mul] at hs
    exact hv.trans (hs.trans (congrArg (fun c => a (z, ω) * c) hg))
  have hvint : Integrable (fun z => V (F z)) μ := V.toContinuousLinearMap.integrable_comp hF
  have h := GaussianAnalysis.integral_l2_coeFn μ (P.prod ρ) (fun z => V (F z)) H hvint hm hVF
  rw [V.integral_comp_comm F] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h, hV (∫ z, F z ∂μ)] with ω hω hv
  filter_upwards [hω, hv] with q hq hvq
  exact ⟨hq.1, hvq.symm.trans hq.2⟩

/-- The unique common chaos action transfers its norm and orthogonality to identified kernels; [BI-6.1]. -/
theorem initialChaosAction_kernel_comparisons {Ω : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω)
    (B : Ω → C(ℝ, ℝ))
    (I : (n : ℕ) → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (J : (n : ℕ) → initialChronologicalKernelSpace P B n →L[ℝ] Lp ℝ 2 P)
    (hu : ∀ J', IsInitialChaosAction P B I J' → J' = J)
    (hn : ∀ n (F : initialChronologicalKernelSpace P B n), ‖J n F‖ = ‖F.1‖)
    (ho :
      ∀ n j,
        n ≠ j →
          ∀ (F : initialChronologicalKernelSpace P B n) (G : initialChronologicalKernelSpace P B j),
            inner ℝ (J n F) (J j G) = 0)
    (K : (n : ℕ) → Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P)
    (hK : ∀ n, K n ∈ initialChronologicalKernelSpace P B n)
    (Q : ℕ → Lp ℝ 2 P)
    (hQ : ∀ n, Q n = J n ⟨K n, hK n⟩) :
    (∀ n,
        ∃ hK : K n ∈ initialChronologicalKernelSpace P B n,
          ∀ J', IsInitialChaosAction P B I J' → Q n = J' n ⟨K n, hK⟩) ∧
    (∀ n, ‖Q n‖ ^ 2 = ‖K n‖ ^ 2) ∧
    (∀ n j, n ≠ j → inner ℝ (Q n) (Q j) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    refine ⟨hK n, ?_⟩
    intro J' hJ'
    exact (hu J' hJ').symm ▸ hQ n
  · intro n
    rw [hQ, hn]
  · intro n j hnj
    rw [hQ, hQ]
    exact ho n j hnj _ _

section KernelIntegrals
variable {A Ω : Type*}
variable [MeasurableSpace A]
variable [MeasurableSpace Ω]
variable (μ : Measure A)

/-- The chronological-kernel Bochner integral has the initial-environment section formula; [BI-6.1]. -/
theorem integral_initialChronologicalKernel_sections [SigmaFinite μ]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    (B : Ω → C(ℝ, ℝ))
    (hB : Measurable B)
    (n : ℕ)
    (F : A → initialChronologicalKernelSpace P B n)
    (hF : Integrable F μ)
    (G : A → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))
    (hG : StronglyMeasurable G)
    (a : A × Ω → ℝ)
    (ha : StronglyMeasurable a)
    (hr : ∀ z, ((F z).1 : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) =ᵐ[P] fun ω => a (z, ω) • G z) :
    ∀ᵐ ω ∂P, Integrable (fun z => a (z, ω) • G z) μ ∧
    ((∫ z, F z ∂μ : initialChronologicalKernelSpace P B n).1 : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) ω =
      ∫ z, a (z, ω) • G z ∂μ := by
  let : CompleteSpace (initialChronologicalKernelSpace P B n) :=
    (isClosed_initialChronologicalKernelSpace P B hB n).isComplete.completeSpace_coe
  have h :=
    GaussianAnalysis.integral_parameterized_image_ae_provider μ P (initialChronologicalKernelSpace P B n).subtypeL F hF
      (fun p => a p • G p.1) (ha.smul (hG.comp_measurable measurable_fst)) (Eventually.of_forall fun z => (hr z).symm)
  filter_upwards [h.2.1, h.2.2.2.2] with ω hω hω'
  exact ⟨hω, hω'.symm⟩

/-- A bounded chaos action commutes with the initial chronological-kernel Bochner integral; [BI-6.1]. -/
theorem initialChaosAction_integral (P : Measure Ω)
    (B : Ω → C(ℝ, ℝ))
    (hB : Measurable B)
    (n : ℕ)
    (J : initialChronologicalKernelSpace P B n →L[ℝ] Lp ℝ 2 P)
    (F : A → initialChronologicalKernelSpace P B n)
    (hF : Integrable F μ)
    (U : A → Lp ℝ 2 P)
    (hU : ∀ z, U z = J (F z)) :
    ∃ K : Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P,
      ∃ hK : K ∈ initialChronologicalKernelSpace P B n,
        K = (∫ z, F z ∂μ : initialChronologicalKernelSpace P B n).1 ∧
        K = (∫ z, (F z).1 ∂μ) ∧
        (∫ z, U z ∂μ) = J ⟨K, hK⟩ := by
  let : CompleteSpace (initialChronologicalKernelSpace P B n) :=
    (isClosed_initialChronologicalKernelSpace P B hB n).isComplete.completeSpace_coe
  let K' : initialChronologicalKernelSpace P B n := ∫ z, F z ∂μ
  refine ⟨K'.1, K'.2, rfl, ?_, ?_⟩
  · exact ((initialChronologicalKernelSpace P B n).subtypeL.integral_comp_comm hF).symm
  · change (∫ z, U z ∂μ) = J (∫ z, F z ∂μ)
    simp_rw [hU]
    exact J.integral_comp_comm hF

/-- Vector and scalar Fubini give both representatives of an integrated chronological kernel; [BI-6.1]. -/
theorem integral_initialChronologicalKernel_section_pair [SigmaFinite μ]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    (B : Ω → C(ℝ, ℝ))
    (hB : Measurable B)
    (n : ℕ)
    (F : A → initialChronologicalKernelSpace P B n)
    (hF : Integrable F μ)
    (G : A → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))
    (hG : StronglyMeasurable G)
    (g : A × (Fin n → ℝ × ℝ) → ℝ)
    (hg : StronglyMeasurable g)
    (hGr : ∀ z, (G z : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume] fun q => g (z, q))
    (a : A × Ω → ℝ)
    (ha : StronglyMeasurable a)
    (hr : ∀ z, ((F z).1 : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) =ᵐ[P] fun ω => a (z, ω) • G z)
    (K : Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P)
    (hKs : K = (∫ z, F z ∂μ : initialChronologicalKernelSpace P B n).1)
    (hKo : K = ∫ z, (F z).1 ∂μ) :
    (∀ᵐ ω ∂P, Integrable (fun z => a (z, ω) • G z) μ ∧ K ω = ∫ z, a (z, ω) • G z ∂μ) ∧
    (∀ᵐ ω ∂P, ∀ᵐ q : Fin n → ℝ × ℝ ∂volume, Integrable (fun z => a (z, ω) * g (z, q)) μ ∧
      K ω q = ∫ z, a (z, ω) * g (z, q) ∂μ) := by
  constructor
  · rw [hKs]
    exact integral_initialChronologicalKernel_sections μ P B hB n F hF G hG a ha hr
  · rw [hKo]
    exact integral_L2_kernel_sections μ P volume (fun z => (F z).1)
      ((initialChronologicalKernelSpace P B n).subtypeL.integrable_comp hF) G g hg hGr a ha hr

/-- An integrable common envelope permits termwise integration in the common chronological chaos action; [BI-6.1]. -/
theorem exists_integrated_initialChaos_series (P : Measure Ω)
    (B : Ω → C(ℝ, ℝ))
    (hB : Measurable B)
    (J : (n : ℕ) → initialChronologicalKernelSpace P B n →L[ℝ] Lp ℝ 2 P)
    (F : (n : ℕ) → A → initialChronologicalKernelSpace P B n)
    (U : ℕ → A → Lp ℝ 2 P)
    (L : A → Lp ℝ 2 P)
    (a : A → ℝ)
    (c : ℕ → ℝ)
    (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hU : ∀ n, AEStronglyMeasurable (U n) μ)
    (ha : Integrable a μ)
    (hc : Summable c)
    (hFb : ∀ n z, ‖(F n z).1‖ ≤ a z * c n)
    (hUb : ∀ n z, ‖U n z‖ ≤ a z * c n)
    (hUF : ∀ n z, U n z = J n (F n z))
    (hs : ∀ z, HasSum (fun n => U n z) (L z)) :
    ∃ K : (n : ℕ) → Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P,
      ∃ hK : ∀ n,
        K n ∈ initialChronologicalKernelSpace P B n, ∃ (Q : ℕ → Lp ℝ 2 P) (Z : Lp ℝ 2 P), Integrable L μ ∧
        (∀ n, Integrable (U n) μ) ∧
        (∀ n, Integrable (F n) μ) ∧
        (∀ n, K n = (∫ z, F n z ∂μ : initialChronologicalKernelSpace P B n).1) ∧
        (∀ n, K n = ∫ z, (F n z).1 ∂μ) ∧
        (∀ n, Q n = J n ⟨K n, hK n⟩) ∧
        (∀ n, Q n = ∫ z, U n z ∂μ) ∧
        Z = (∫ z, L z ∂μ) ∧
        Summable (fun n => ‖Q n‖) ∧
        HasSum Q Z := by
  classical
  obtain ⟨hLi, hUi, hQsum, hQseries⟩ := integrable_hasSum_of_scalar_bound μ U L a c hU ha hc hUb hs
  have hFi (n : ℕ) : Integrable (F n) μ := (ha.mul_const _).mono' (hF n) (Eventually.of_forall (hFb n))
  choose K hK hKs hKo hQ using fun n =>
    initialChaosAction_integral μ P B hB n (J n) (F n) (hFi n) (U n) (hUF n)
  exact
    ⟨K, hK, (fun n => ∫ z, U n z ∂μ), (∫ z, L z ∂μ), hLi, hUi, hFi, hKs, hKo, hQ, fun _ => rfl, rfl, hQsum, hQseries⟩

end KernelIntegrals

/-- The scalar path-integral representative identifies a random kernel with its named spatial convolution; [BI-6.1]. -/
theorem initialKernel_path_coefficient {Ω : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    (S : Setting P)
    (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (ν : StandardWienerLaw)
    (n : ℕ)
    (s : ℝ)
    (T : ℝ≥0)
    (hT : 0 < T)
    (x : ℝ)
    (K : Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P)
    (hK :
      ∀ᵐ ω ∂P,
        ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
          Integrable
            (fun X => mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) * pathChronologicalKernel φ ε s T X n z)
            (referencePathLaw ν T x) ∧
      K ω z = ∫ X, mollifiedInitialProfile φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) *
        pathChronologicalKernel φ ε s T X n z ∂referencePathLaw ν T x) :
    ∀ᵐ ω ∂P,
      ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
        ∃ hb : ∀ u : Fin n → ℝ,
          Integrable (fun y =>
            GreensCDRP.rhoK n s y (s + T) x (fun i => ((z i).1, u i)) *
              mollifiedInitialProfile φ ε (S.B ω) y),
          ∃ hc : Integrable (fun u : Fin n → ℝ =>
            initialChaosKernel n s ⟨T, hT⟩ x (mollifiedInitialProfile φ ε (S.B ω))
              (fun i => (z i).1) u (hb u) * ∏ i, φ.rescale ε (u i - (z i).2)), K ω z
            =
              mollifiedInitialChaosKernel φ ε n s ⟨T, hT⟩ x (mollifiedInitialProfile φ ε (S.B ω)) (fun i => (z i).1)
                (fun i => (z i).2) hb hc := by
  filter_upwards [hK, brownian_ae_linear_envelope_provider P S] with ω hω hbrown
  filter_upwards [hω] with z hz
  let hb := fun u => mollifiedInitialProfile_endpoint_integrable φ ε (S.B ω) hbrown n s ⟨T, hT⟩ x (fun i => (z i).1) u
  obtain ⟨hc, hcoeff⟩ :=
    integral_pathChronologicalKernel φ ε ν n s T hT x (fun i => (z i).1) (fun i => (z i).2)
      (mollifiedInitialProfile φ ε (S.B ω)) (mollifiedHeight_smooth_provider φ ε (S.B ω)).2.1.continuous.rexp.measurable
      (fun y =>
    (Real.exp_pos _).le) hb hz.1
  exact ⟨hb, hc, hz.2.trans hcoeff⟩

end KPZInvariance
end
