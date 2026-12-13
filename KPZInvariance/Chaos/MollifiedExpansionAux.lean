module

public import KPZInvariance.Chaos.MollifiedExpansionRepresentative

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- The named spatially mollified kernel expands to the original nested `rhoK` formula, with both integrability
conditions retained; [BI-6.1]. -/
theorem mollifiedInitialChaosKernel_eq_integral_rhoK_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (n : ℕ)
    (s : ℝ)
    (T : {a : ℝ // 0 < a})
    (x : ℝ)
    (b : ℝ → ℝ)
    (r z : Fin n → ℝ)
    (hb : ∀ u : Fin n → ℝ, Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * b y))
    (hc : Integrable (fun u : Fin n → ℝ => initialChaosKernel n s T x b r u (hb u) * ∏ i, φ.rescale ε (u i - z i))) :
    (∀ u : Fin n → ℝ, Integrable (fun y =>
      GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * b y)) ∧
    Integrable (fun u : Fin n → ℝ =>
      (∫ y, GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * b y) *
        ∏ i, φ.rescale ε (u i - z i)) ∧
    mollifiedInitialChaosKernel φ ε n s T x b r z hb hc =
      ∫ u : Fin n → ℝ,
        (∫ y, GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * b y) *
          ∏ i, φ.rescale ε (u i - z i) := by
  exact ⟨hb, hc, rfl⟩

/-- The empty spatial convolution retains `P_T b(x)`; [BI-6.1]. This distinguishes the initial-data order zero from the
frozen-path constant one. -/
theorem mollifiedInitialChaosKernel_zero_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (s : ℝ)
    (T : {a : ℝ // 0 < a})
    (x : ℝ)
    (b : ℝ → ℝ)
    (r z : Fin 0 → ℝ)
    (hb : ∀ u : Fin 0 → ℝ, Integrable (fun y => GreensCDRP.rhoK 0 s y (s + T) x (fun i => (r i, u i)) * b y))
    (hc : Integrable (fun u : Fin 0 → ℝ => initialChaosKernel 0 s T x b r u (hb u) * ∏ i, φ.rescale ε (u i - z i))) :
    ∃ hheat : Integrable (fun y => GreensCDRP.heat T (x - y) * b y),
      mollifiedInitialChaosKernel φ ε 0 s T x b r z hb hc =
        initialHeatAverage T b x hheat := by
  -- The singleton empty tensor has unit volume and an empty product equal to one.
  obtain ⟨hheat, hzero⟩ := initialChaosKernel_zero_provider s T x b r z (hb z)
  refine ⟨hheat, ?_⟩
  have hconst (u : Fin 0 → ℝ) : initialChaosKernel 0 s T x b r u (hb u) = initialChaosKernel 0 s T x b r z (hb z) := by
    have hu : u = z := Subsingleton.elim _ _
    subst u
    rfl
  simp only
    [mollifiedInitialChaosKernel, hconst, Fin.prod_univ_zero, mul_one, integral_const, Measure.real,
      MeasureTheory.volume_pi, MeasureTheory.Measure.pi_univ, Fin.prod_univ_zero, ENNReal.toReal_one, one_smul]
  exact hzero

/-- For each frozen path, the general Wick expansion is an expansion in the accepted GreensCDRP integrals. Full tensor
integrals are `n!` times chronological integrals, so the latter have coefficient one. The two order-zero integrals are
one, and the term norms are summable; [BI-6.1]. The asserted formulas identify actual L² classes, rather than choosing a
samplewise linear version of the white noise on all Hilbert tests. -/
theorem exists_pathWickWeight_chronological_expansion_provider {Ω ι : Type*}
    [MeasurableSpace Ω]
    [Encodable ι]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (I : (n : ℕ) → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P W n (I n))
    (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (s : ℝ)
    (T : ℝ≥0) :
    ∃ (F G : (n : ℕ) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) →
        Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))
      (E : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) → Lp ℝ 2 P),
      (∀ n, Continuous (F n) ∧
        Continuous (G n)) ∧
      (∀ n X, (F n X : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume]
        GaussianAnalysis.tensorKernel
          (fun _ : Fin n => frozenPathFunction s T (φ.rescale ε) X)) ∧
      (∀ n X, (G n X : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume]
        pathChronologicalKernel φ ε s T X n) ∧
      (∀ X, (E X : Ω → ℝ) =ᵐ[P] pathWickWeight b W φ ε s T X) ∧
      (∀ n X, I n (F n X) = (Nat.factorial n : ℝ) • I n (G n X)) ∧
      (∀ X, (I 0 (F 0 X) : Ω → ℝ) =ᵐ[P] (fun _ => 1)) ∧
      (∀ X, (I 0 (G 0 X) : Ω → ℝ) =ᵐ[P] (fun _ => 1)) ∧
      (∀ n X, ‖I n (F n X)‖ ^ 2 =
        (Nat.factorial n : ℝ) * ((T : ℝ) * φ.covariance ε 0) ^ n) ∧
      (∀ n X, ‖I n (G n X)‖ ^ 2 =
        ((T : ℝ) * φ.covariance ε 0) ^ n / (Nat.factorial n : ℝ)) ∧
      (∀ X n j, n ≠ j → inner ℝ (I n (G n X)) (I j (G j X)) = 0) ∧
      (∀ X, Summable (fun n => ‖I n (G n X)‖)) ∧
      (∀ X, HasSum (fun n => I n (G n X)) (E X)) ∧
      (∀ X, HasSum (fun n => (Nat.factorial n : ℝ)⁻¹ • I n (F n X)) (E X)) := by
  classical
  let F (n : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    GaussianAnalysis.tensorLp (volume : Measure (ℝ × ℝ)) n (fun _ => pathKernel φ ε s T X)
  let D (n : ℕ) := {z : Fin n → ℝ × ℝ | StrictMono (fun i => (z i).1)}
  let G (n : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    kernelRestriction volume (D n) (measurableSet_kernelChronology n) (F n X)
  -- Tensor products and chronological restriction preserve continuous path dependence.
  have hcont (n : ℕ) : Continuous (F n) ∧ Continuous (G n) := by
    have hf : Continuous (F n) :=
      (continuous_tensorLp volume n).comp (continuous_pi fun _ => (pathKernel_continuity_provider φ ε s T).2.2.1)
    exact ⟨hf, (kernelRestriction volume (D n) (measurableSet_kernelChronology n)).continuous.comp hf⟩
  have hF (n : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
      (F n X : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume]
        GaussianAnalysis.tensorKernel (fun _ : Fin n => frozenPathFunction s T (φ.rescale ε) X) := by
    have hcoord :
        ∀ᵐ z : Fin n → ℝ × ℝ ∂volume, ∀ i, pathKernel φ ε s T X (z i) = frozenPathFunction s T (φ.rescale ε) X (z i) :=
      ae_all_iff.mpr fun i =>
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure (ℝ × ℝ))) i).ae
          (pathKernel_coe_provider φ ε s T X).1
    filter_upwards [(GaussianAnalysis.tensorLp_spec volume n (fun _ => pathKernel φ ε s T X)).1, hcoord] with z hz hc
    simp only [F, hz, GaussianAnalysis.tensorKernel, hc]
  have hG (n : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
      (G n X : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume] pathChronologicalKernel φ ε s T X n := by
    filter_upwards [kernelRestriction_coe volume (D n) (measurableSet_kernelChronology n) (F n X), hF n X] with z hz hf
    rw [hz]
    by_cases h : StrictMono (fun i => (z i).1)
    · rw [Set.indicator_of_mem (show z ∈ D n from h), hf]
      simp only
        [pathChronologicalKernel, GaussianAnalysis.chronologicalTensorKernel, h, ↓reduceIte,
          GaussianAnalysis.tensorKernel]
    · rw [Set.indicator_of_notMem (show z ∉ D n from h)]
      simp only [pathChronologicalKernel, GaussianAnalysis.chronologicalTensorKernel, h, ↓reduceIte]
  -- Apply the accepted deterministic Wick expansion separately to each frozen test.
  choose G₀ E hG₀ hE hzero hnorm horth hsumm hsum using fun X =>
    GaussianAnalysis.exists_wickExp_chronological_expansion_provider (volume : Measure ℝ) P W hW I hI (pathKernel φ ε s T X)
  have hsame (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) (n : ℕ) : G₀ X n = G n X :=
    Lp.ext ((hG₀ X n).trans ((pathChronologicalKernel_ae_eq φ ε s T X n).trans (hG n X).symm))
  have hrel (n : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
      I n (F n X) = (Nat.factorial n : ℝ) • I n (G n X) ∧
      ‖I n (F n X)‖ ^ 2 = (Nat.factorial n : ℝ) * ((T : ℝ) * φ.covariance ε 0) ^ n := by
    obtain ⟨F', G', hf, hg, hr, _, _, hn, _⟩ :=
      GaussianAnalysis.tensorKernel_chronological_normalization_provider (volume : Measure ℝ) P W hW n (I n) (hI n)
        (pathKernel φ ε s T X)
    have hfeq : F' = F n X :=
      Lp.ext (hf.trans (GaussianAnalysis.tensorLp_spec volume n (fun _ => pathKernel φ ε s T X)).1.symm)
    have hgeq : G' = G n X := Lp.ext (hg.trans ((pathChronologicalKernel_ae_eq φ ε s T X n).trans (hG n X).symm))
    rw [hfeq, hgeq] at hr
    rw [hfeq, pow_mul, (pathKernel_contractions_provider φ ε s T X X).2.2.2.2.1] at hn
    exact ⟨hr, hn⟩
  refine ⟨F, G, E, hcont, hF, hG, ?_, fun n X => (hrel n X).1, ?_, ?_, fun n X => (hrel n X).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro X
    have hrep := (GaussianAnalysis.basisSeriesRepresentative_spec_provider P b W hW (pathKernel φ ε s T X)).2.2
    filter_upwards [hE X, hrep] with ω he hr
    simp only [he, pathWickWeight, GaussianAnalysis.wickExp, hr]
  · intro X
    have hz := (hrel 0 X).1
    simp only [Nat.factorial_zero, Nat.cast_one, one_smul] at hz
    rw [hz, ← hsame X 0]
    exact hzero X
  · intro X
    rw [← hsame X 0]
    exact hzero X
  · intro n X
    rw [← hsame X n, hnorm X n, pow_mul, (pathKernel_contractions_provider φ ε s T X X).2.2.2.2.1]
  · intro X n j hnj
    rw [← hsame X n, ← hsame X j]
    exact horth X n j hnj
  · intro X
    simpa only [hsame] using hsumm X
  · intro X
    simpa only [hsame] using hsum X
  · intro X
    have hscaled (n : ℕ) : (Nat.factorial n : ℝ)⁻¹ • I n (F n X) = I n (G₀ X n) :=
      by
        rw [(hrel n X).1, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul, hsame]
    exact (hsum X).congr_fun hscaled

/-- At fixed scale the exact squared Wick remainder is independent of the reference path: it is the exponential-series
tail with variance `T Rε(0)`. The partial sum retains orders zero through `N`; the bound tends to zero uniformly over
all frozen paths. Here `G` is any L² representation of the literal kernels, not an assumed expansion or estimate;
[BI-6.1]. -/
theorem pathWickWeight_chronological_tail_provider {Ω ι : Type*}
    [MeasurableSpace Ω]
    [Encodable ι]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (I : (n : ℕ) → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P W n (I n))
    (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (s : ℝ)
    (T : ℝ≥0)
    (G : (n : ℕ) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))
    (hG : ∀ n X, (G n X : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume] pathChronologicalKernel φ ε s T X n) :
    (∀ (N : ℕ) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)),
      MemLp (fun ω => pathWickWeight b W φ ε s T X ω -
        ∑ n ∈ Finset.range (N + 1), (I n (G n X) : Ω → ℝ) ω) 2 P ∧
      Integrable (fun ω => (pathWickWeight b W φ ε s T X ω -
        ∑ n ∈ Finset.range (N + 1), (I n (G n X) : Ω → ℝ) ω) ^ 2) P ∧
      (∫ ω, (pathWickWeight b W φ ε s T X ω -
        ∑ n ∈ Finset.range (N + 1), (I n (G n X) : Ω → ℝ) ω) ^ 2 ∂P) =
        ∑' j : ℕ, ((T : ℝ) * φ.covariance ε 0) ^ (N + 1 + j) /
          (Nat.factorial (N + 1 + j) : ℝ)) ∧
    Tendsto (fun N : ℕ => Real.sqrt
      (∑' j : ℕ, ((T : ℝ) * φ.covariance ε 0) ^ (N + 1 + j) /
        (Nat.factorial (N + 1 + j) : ℝ))) atTop (𝓝 0) := by
  -- Match the literal path kernels with the Hilbert-test representatives.
  have hG' (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) (n : ℕ) :
      (G n X : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume]
        GaussianAnalysis.chronologicalTensorKernel (pathKernel φ ε s T X : ℝ × ℝ → ℝ) n :=
    (hG n X).trans (pathChronologicalKernel_ae_eq φ ε s T X n).symm
  have hweight (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
      pathWickWeight b W φ ε s T X =ᵐ[P] GaussianAnalysis.wickExp W (pathKernel φ ε s T X) := by
    have hrep := (GaussianAnalysis.basisSeriesRepresentative_spec_provider P b W hW (pathKernel φ ε s T X)).2.2
    filter_upwards [hrep] with ω hω
    simp only [pathWickWeight, GaussianAnalysis.wickExp, hω]
  -- The accepted deterministic expansion supplies the exact squared remainder.
  refine ⟨?_, ?_⟩
  · intro N X
    have herr :=
      GaussianAnalysis.wickExp_chronological_partialSum_error_provider (volume : Measure ℝ) P W hW I hI
        (pathKernel φ ε s T X) (fun n => G n X) (hG' X) N
    have heq :
        (fun ω => pathWickWeight b W φ ε s T X ω - ∑ n ∈ Finset.range (N + 1), (I n (G n X) : Ω → ℝ) ω) =ᵐ[P] fun ω =>
          GaussianAnalysis.wickExp W (pathKernel φ ε s T X) ω - ∑ n ∈ Finset.range (N + 1), (I n (G n X) : Ω → ℝ) ω := by
      filter_upwards [hweight X] with ω hω
      rw [hω]
    refine ⟨(memLp_congr_ae heq).mpr herr.1, herr.2.1.congr (heq.fun_comp (fun u : ℝ => u ^ 2)).symm, ?_⟩
    calc
      _ = _ := integral_congr_ae (heq.fun_comp (fun u : ℝ => u ^ 2))
      _ = _ := herr.2.2.2
      _ = _ := ?_
    apply tsum_congr
    intro j
    rw [pow_mul, (pathKernel_contractions_provider φ ε s T X X).2.2.2.2.1]
  · -- The numerical exponential-series tail tends to zero independently of X.
    have hvar : 0 ≤ (T : ℝ) * φ.covariance ε 0 := by
        rw [← (pathKernel_contractions_provider φ ε s T 0 0).2.2.2.2.1]
        exact sq_nonneg _
    have htail := (GaussianAnalysis.summable_wick_tail_majorant_provider (Real.sqrt ((T : ℝ) * φ.covariance ε 0))).2.2
    simpa only [pow_mul, Real.sq_sqrt hvar] using htail

/-- Reversing the reference-path observation times gives the source chronological coefficient; [BI-6.1]. -/
theorem referencePathLaw_chronological_lintegral (ν : StandardWienerLaw)
    (n : ℕ)
    (s : ℝ)
    (T : ℝ≥0)
    (hT : 0 < T)
    (x : ℝ)
    (r : Fin n → ℝ)
    (hr : StrictMono r)
    (hr0 : ∀ i, s < r i)
    (hrT : ∀ i, r i < s + T)
    (b : ℝ → ℝ≥0∞)
    (hb : Measurable b)
    (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ X : C(Set.Icc (0 : ℝ) (T : ℝ),
      ℝ), b (X ⟨T, T.2, le_rfl⟩) * ∏ i : Fin n, f i (X ⟨s + T - r i, by linarith only [hrT i], by linarith only [hr0 i]⟩)
      ∂referencePathLaw ν T x)
      = ∫⁻ u : Fin n → ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i))) * b y *
        ∏ i, f i (u i) := by
  let q : Fin n → ℝ≥0 := fun i => ⟨s + T - r i.rev, by linarith only [hrT i.rev]⟩
  have hqp (i : Fin n) : 0 < q i := show (0 : ℝ) < s + T - r i.rev by linarith only [hrT i.rev]
  have hqT (i : Fin n) : q i < T := show s + T - r i.rev < (T : ℝ) by linarith only [hr0 i.rev]
  have hq : StrictMono q := by
    intro i j hij
    have h := hr (Fin.rev_strictAnti hij)
    change s + T - r i.rev < s + T - r j.rev
    exact sub_lt_sub_left h _
  let τ : Fin (n + 2) → ℝ≥0 := Fin.cons (α := fun _ => ℝ≥0) 0 (Fin.snoc q T)
  have hsnoc : StrictMono (Fin.snoc (α := fun _ => ℝ≥0) q T) := by
    rw [← Fin.insertNth_last']
    apply (Fin.strictMono_insertNth_iff (Fin.last n) T q).mpr
    refine ⟨hq, fun i _ => hqT i, ?_⟩
    intro i hi
    exact (not_le_of_gt i.castSucc_lt_last hi).elim
  have hτ : StrictMono τ := Fin.strictMono_cons.mpr ⟨fun i =>
    Fin.lastCases (by simpa only [Fin.snoc_last] using hT) (fun j => by simpa only [Fin.snoc_castSucc] using hqp j) i, hsnoc⟩
  have hτ0 : τ 0 = 0 := Fin.cons_zero _ _
  have hτT : τ (Fin.last (n + 1)) = T := by
    change Fin.snoc (α := fun _ => ℝ≥0) q T (Fin.last n) = T
    exact Fin.snoc_last (α := fun _ => ℝ≥0) _ _
  have hτq (i : Fin n) : τ i.succ.castSucc = q i :=
    by
      simp only [τ, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]
  let J : (Fin n → ℝ) × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (GreensCDRP.rhoK n 0 x T p.2 (fun i => (q i, p.1 i))) * b p.2 * ∏ i, f i.rev (p.1 i)
  have mJ : Measurable J := by
    apply Measurable.mul
    · apply Measurable.mul
      · exact
          (measurable_rhoK_comp n measurable_const measurable_const measurable_const measurable_snd
              (.of_eval fun i => measurable_const.prodMk ((measurable_pi_apply i).comp measurable_fst))).ennreal_ofReal
      · exact hb.comp measurable_snd
    · exact Finset.measurable_prod _ (fun i _ => (hf i.rev).comp ((measurable_pi_apply i).comp measurable_fst))
  let M : (Fin n → ℝ) → ℝ≥0∞ := fun u => ∫⁻ y, J (u, y)
  have mM : Measurable M := mJ.lintegral_prod_right'
  have hreverse (u : Fin n → ℝ) (y : ℝ) :
      GreensCDRP.rhoK n 0 x T y (fun i => (q i, u i.rev)) = GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) := by
    have hsT : -s + (s + T) = (T : ℝ) := by ring
    have hh := GreensCDRP.rhoK_shift n (-(s + T)) x (-s) y (s + T) 0 (fun i => (-r i.rev, u i.rev))
    simp only [neg_add_cancel, hsT, add_zero, neg_add_eq_sub] at hh
    exact hh.trans (GreensCDRP.rhoK_time_reflection_reverse n s y (s + T) x (fun i => (r i, u i)))
  have he := (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm).lintegral_comp mM
  have he' : (∫⁻ u : Fin n → ℝ, M (fun i => u i.rev)) = ∫⁻ u, M u := by
    have heq (u : Fin n → ℝ) :     (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm) u = (fun i => u i.rev) := by
      funext i
      have hh := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) Fin.revPerm u i.rev
      rw [MeasurableEquiv.coe_piCongrLeft]
      simpa only [Fin.revPerm_apply, Fin.rev_rev] using hh
    simpa only [heq] using he
  calc
    _ = ∫⁻ w : C(ℝ≥0, ℝ), b (x + w T) * ∏ i : Fin n, f i (x + w ⟨s + T - r i, by linarith only [hrT i]⟩) ∂ν.1.toMeasure := by
      have hm :
          Measurable
            (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
                b (X ⟨T, T.2, le_rfl⟩) *
                  ∏ i : Fin n, f i (X ⟨s + T - r i, by linarith only [hrT i], by linarith only [hr0 i]⟩)) :=
        (hb.comp (ContinuousMap.measurable_eval _)).mul
          (Finset.measurable_prod _ (fun i _ => (hf i).comp (ContinuousMap.measurable_eval _)))
      exact lintegral_map hm (PathLaws.measurable_segment T x)
    _ = ∫⁻ w : C(ℝ≥0, ℝ), b (x + w (τ (Fin.last (n + 1)))) * ∏ i : Fin n, f i.rev (x + w (τ i.succ.castSucc)) ∂ν.1.toMeasure := by
      apply lintegral_congr
      intro w
      rw [hτT]
      congr 1
      simp only [hτq]
      exact (Fintype.prod_equiv Fin.revPerm _ _ (fun _ => rfl)).symm
    _ = ∫⁻ u, M u := by
      have hd := brownian_grid_rhoK_lintegral ν n τ hτ hτ0 x b hb (fun i => f i.rev) (fun i => hf i.rev)
      simpa only [hτT, hτq] using hd
    _ = ∫⁻ u : Fin n → ℝ, M (fun i => u i.rev) := he'.symm
    _ = _ := by
      apply lintegral_congr
      intro u
      apply lintegral_congr
      intro y
      simp only [J, hreverse]
      congr 1
      exact Fintype.prod_equiv Fin.revPerm _ _ (fun _ => rfl)

/-- On the chronological time band the literal path kernel is the observed mollifier product; [BI-6.1]. -/
theorem pathChronologicalKernel_of_mem (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (n : ℕ)
    (s : ℝ)
    (T : ℝ≥0)
    (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
    (r z : Fin n → ℝ)
    (hr : r ∈ chronologicalTimeRegion n s (s + T)) :
    pathChronologicalKernel φ ε s T X n (fun i => (r i, z i)) =
      ∏ i, φ.rescale ε (X ⟨s + T - r i, by linarith only [(hr.2 i).2], by linarith only [(hr.2 i).1]⟩ - z i) := by
  simp only [pathChronologicalKernel, GaussianAnalysis.chronologicalTensorKernel, hr.1, ↓reduceIte]
  apply Finset.prod_congr rfl
  intro i _
  rw
    [frozenPathFunction,
      Set.indicator_of_mem (show (r i, z i) ∈ Set.Ioo s (s + T) ×ˢ (Set.univ : Set ℝ) from ⟨hr.2 i, Set.mem_univ _⟩)]
  change φ.rescale ε (Set.IccExtend T.2 X (s + T - r i) - z i) = _
  rw
    [Set.IccExtend_of_mem T.2 X
        (show s + T - r i ∈ Set.Icc (0 : ℝ) (T : ℝ) from ⟨by linarith only [(hr.2 i).2], by linarith only [(hr.2 i).1]⟩)]
  rfl

/-- Tonelli converts the reference observation product into spatial convolution, with its integrability; [BI-6.1]. -/
theorem integral_pathChronologicalKernel_of_mem (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (ν : StandardWienerLaw)
    (n : ℕ)
    (s : ℝ)
    (T : ℝ≥0)
    (hT : 0 < T)
    (x : ℝ)
    (r z : Fin n → ℝ)
    (hr : r ∈ chronologicalTimeRegion n s (s + T))
    (b : ℝ → ℝ)
    (hbm : Measurable b)
    (hbn : ∀ y, 0 ≤ b y)
    (hb : ∀ u : Fin n → ℝ, Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * b y))
    (hX :
      Integrable
        (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
            b (X ⟨T, T.2, le_rfl⟩) * pathChronologicalKernel φ ε s T X n (fun i => (r i, z i)))
        (referencePathLaw ν T x)) :
    ∃ hc :
      Integrable (fun u : Fin n → ℝ => initialChaosKernel n s ⟨T, hT⟩ x b r u (hb u) * ∏ i, φ.rescale ε (u i - z i)),
      (∫ X : C(Set.Icc (0 : ℝ) (T : ℝ),
        ℝ), b (X ⟨T, T.2, le_rfl⟩) * pathChronologicalKernel φ ε s T X n (fun i => (r i, z i))
        ∂referencePathLaw ν T x)
        = mollifiedInitialChaosKernel φ ε n s ⟨T, hT⟩ x b r z hb hc := by
  have hφ (y : ℝ) : 0 ≤ φ.rescale ε y := (φ.rescale_properties_provider ε).2.2.1 y
  have hφm : Measurable (φ.rescale ε) := (φ.rescale_properties_provider ε).1.continuous.measurable
  let V : (Fin n → ℝ) → ℝ := fun u => ∏ i, φ.rescale ε (u i - z i)
  have hV : Measurable V := Finset.measurable_prod _ (fun i _ =>
    hφm.comp ((measurable_pi_apply i).sub_const _))
  have hVn (u : Fin n → ℝ) : 0 ≤ V u := Finset.prod_nonneg fun i _ => hφ _
  let A : (Fin n → ℝ) → ℝ := fun u => initialChaosKernel n s ⟨T, hT⟩ x b r u (hb u)
  have hAm : Measurable A := by
    change Measurable (fun u : Fin n → ℝ => ∫ y : ℝ, GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * b y)
    have hm : Measurable (fun p : (Fin n → ℝ) × ℝ =>
        GreensCDRP.rhoK n s p.2 (s + T) x (fun i => (r i, p.1 i)) * b p.2) :=
      (measurable_rhoK_comp n measurable_const measurable_snd measurable_const
        measurable_const (.of_eval fun i =>
          measurable_const.prodMk ((measurable_pi_apply i).comp measurable_fst))).mul
            (hbm.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hAn (u : Fin n → ℝ) : 0 ≤ A u := integral_nonneg fun y =>
    mul_nonneg (GreensCDRP.rhoK_nonneg _ _ _ _ _ _) (hbn y)
  have hA (u : Fin n → ℝ) :
      (∫⁻ y, ENNReal.ofReal (GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i))) * ENNReal.ofReal (b y)) =
        ENNReal.ofReal (A u) := by
    simp_rw [← ENNReal.ofReal_mul (GreensCDRP.rhoK_nonneg _ _ _ _ _ _)]
    exact (ofReal_integral_eq_lintegral_ofReal (hb u)
          (Eventually.of_forall fun y => mul_nonneg (GreensCDRP.rhoK_nonneg _ _ _ _ _ _) (hbn y))).symm
  have hformula :
      (∫⁻ X : C(Set.Icc (0 : ℝ) (T : ℝ),
        ℝ), ENNReal.ofReal (b (X ⟨T, T.2, le_rfl⟩) * pathChronologicalKernel φ ε s T X n (fun i => (r i, z i)))
        ∂referencePathLaw ν T x)
        = ∫⁻ u, ENNReal.ofReal (A u * V u) := by
    have hlaw :=
      referencePathLaw_chronological_lintegral ν n s T hT x r hr.1 (fun i => (hr.2 i).1) (fun i => (hr.2 i).2)
        (fun y => ENNReal.ofReal (b y)) hbm.ennreal_ofReal (fun i y => ENNReal.ofReal (φ.rescale ε (y - z i)))
        (fun i => (hφm.comp (measurable_id.sub_const _)).ennreal_ofReal)
    have hlhs (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
        ENNReal.ofReal (b (X ⟨T, T.2, le_rfl⟩) * pathChronologicalKernel φ ε s T X n (fun i => (r i, z i))) =
          ENNReal.ofReal (b (X ⟨T, T.2, le_rfl⟩)) *
            ∏ i, ENNReal.ofReal
              (φ.rescale ε (X ⟨s + T - r i, by linarith only [(hr.2 i).2], by linarith only [(hr.2 i).1]⟩ - z i)) := by
      rw
        [pathChronologicalKernel_of_mem φ ε n s T X r z hr, ENNReal.ofReal_mul (hbn _),
          ENNReal.ofReal_prod_of_nonneg (fun i _ => hφ _)]
    simp_rw [hlhs]
    rw [hlaw]
    apply lintegral_congr
    intro u
    rw
      [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hφ _), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hA,
        ← ENNReal.ofReal_mul (hAn u)]
  have hn :
      ∀ X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ),
        0 ≤ b (X ⟨T, T.2, le_rfl⟩) * pathChronologicalKernel φ ε s T X n (fun i => (r i, z i)) := by
    intro X
    rw [pathChronologicalKernel_of_mem φ ε n s T X r z hr]
    exact mul_nonneg (hbn _) (Finset.prod_nonneg fun i _ => hφ _)
  have hfin : (∫⁻ u, ENNReal.ofReal (A u * V u)) ≠ ∞ := by
    rw [← hformula]
    exact (lintegral_ofReal_ne_top_iff_integrable hX.aestronglyMeasurable (Eventually.of_forall hn)).mpr hX
  have hc : Integrable (fun u => A u * V u) :=
      (lintegral_ofReal_ne_top_iff_integrable (hAm.mul hV).aestronglyMeasurable
          (Eventually.of_forall fun u => mul_nonneg (hAn u) (hVn u))).mp
      hfin
  refine ⟨hc, ?_⟩
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hX.aestronglyMeasurable).trans
    ((congrArg ENNReal.toReal hformula).trans
        (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => mul_nonneg (hAn u) (hVn u))
            hc.aestronglyMeasurable).symm)

/-- The chronological convolution formula holds also at time-band boundaries, where both kernels vanish; [BI-6.1]. -/
theorem integral_pathChronologicalKernel (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (ν : StandardWienerLaw)
    (n : ℕ)
    (s : ℝ)
    (T : ℝ≥0)
    (hT : 0 < T)
    (x : ℝ)
    (r z : Fin n → ℝ)
    (b : ℝ → ℝ)
    (hbm : Measurable b)
    (hbn : ∀ y, 0 ≤ b y)
    (hb : ∀ u : Fin n → ℝ, Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * b y))
    (hX :
      Integrable
        (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
            b (X ⟨T, T.2, le_rfl⟩) * pathChronologicalKernel φ ε s T X n (fun i => (r i, z i)))
        (referencePathLaw ν T x)) :
    ∃ hc :
      Integrable (fun u : Fin n → ℝ => initialChaosKernel n s ⟨T, hT⟩ x b r u (hb u) * ∏ i, φ.rescale ε (u i - z i)),
      (∫ X : C(Set.Icc (0 : ℝ) (T : ℝ),
        ℝ), b (X ⟨T, T.2, le_rfl⟩) * pathChronologicalKernel φ ε s T X n (fun i => (r i, z i))
        ∂referencePathLaw ν T x)
        = mollifiedInitialChaosKernel φ ε n s ⟨T, hT⟩ x b r z hb hc := by
  classical
  by_cases hr : r ∈ chronologicalTimeRegion n s (s + T)
  · exact integral_pathChronologicalKernel_of_mem φ ε ν n s T hT x r z hr b hbm hbn hb hX
  · have hpath (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) : pathChronologicalKernel φ ε s T X n (fun i => (r i, z i)) = 0 := by
      by_cases hm : StrictMono r
      · have hn : ¬ ∀ i, s < r i ∧ r i < s + T := fun h => hr ⟨hm, h⟩
        obtain ⟨i, hi⟩ := not_forall.mp hn
        simp only [pathChronologicalKernel, GaussianAnalysis.chronologicalTensorKernel, hm, ↓reduceIte]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        exact Set.indicator_of_notMem (show (r i, z i) ∉ Set.Ioo s (s + T) ×ˢ (Set.univ : Set ℝ) from fun h => hi h.1) _
      · simp only [pathChronologicalKernel, GaussianAnalysis.chronologicalTensorKernel, hm, ↓reduceIte]
    have hkernel (u : Fin n → ℝ) : initialChaosKernel n s ⟨T, hT⟩ x b r u (hb u) = 0 :=
      initialChaosKernel_eq_zero_of_not_chronological_provider n s ⟨T, hT⟩ x b r u hr (hb u)
    have hc :
        Integrable (fun u : Fin n → ℝ => initialChaosKernel n s ⟨T, hT⟩ x b r u (hb u) * ∏ i, φ.rescale ε (u i - z i)) := by
      simp only [hkernel, zero_mul]
      exact integrable_zero _ _ _
    refine ⟨hc, ?_⟩
    simp only [hpath, mul_zero, integral_zero, mollifiedInitialChaosKernel, hkernel, zero_mul]

/-- The literal chronological path tensors are measurable jointly in paths and noise coordinates; [BI-6.1]. -/
theorem measurable_pathChronologicalKernel (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (s : ℝ)
    (T : ℝ≥0)
    (n : ℕ) :
    Measurable (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × (Fin n → ℝ × ℝ) => pathChronologicalKernel φ ε s T p.1 n p.2) := by
  unfold pathChronologicalKernel GaussianAnalysis.chronologicalTensorKernel
  apply Measurable.ite ((measurableSet_kernelChronology n).preimage measurable_snd) _ measurable_const
  apply Finset.measurable_prod
  intro i _
  have harg : Continuous (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × (Fin n → ℝ × ℝ) =>
      Set.projIcc 0 (T : ℝ) T.2 (s + T - (p.2 i).1)) :=
    continuous_projIcc.comp (continuous_const.sub (((continuous_apply i).comp continuous_snd).fst))
  have hev : Continuous (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × (Fin n → ℝ × ℝ) =>
      p.1 (Set.projIcc 0 (T : ℝ) T.2 (s + T - (p.2 i).1))) :=
    continuous_eval.comp (continuous_fst.prodMk harg)
  have hf : Measurable (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × (Fin n → ℝ × ℝ) =>
      φ.rescale ε (p.1 (Set.projIcc 0 (T : ℝ) T.2 (s + T - (p.2 i).1)) - (p.2 i).2)) :=
    ((φ.rescale_properties_provider ε).1.continuous.comp (hev.sub (((continuous_apply i).comp continuous_snd).snd))).measurable
  simp only [frozenPathFunction, Set.indicator_apply]
  exact Measurable.ite
    ((measurableSet_Ioo.prod MeasurableSet.univ).preimage ((measurable_pi_apply i).comp measurable_snd)) hf
    measurable_const

end KPZInvariance
end
