module

public import PathLaws.Measure.CountableProbabilityTests
public import PathLaws.Measure.ProbabilityMartingaleTightness
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Scalar tests and the measurable weak limit of probability-valued martingales, used in `1to1`
and `def-mu`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace PathLaws

section ScalarTests

variable {Ω X : Type*} [mΩ : MeasurableSpace Ω]
variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem probability_test_integral_eq_lintegral
    (b : X →ᵇ ℝ) (hb : ∀ x, 0 ≤ b x) (P : ProbabilityMeasure X) :
    Integrable b (P : Measure X) ∧
      (∫ x, b x ∂(P : Measure X)) =
        (∫⁻ x, ENNReal.ofReal (b x) ∂(P : Measure X)).toReal :=
  ⟨b.integrable _, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hb) (b.integrable _).1⟩

private theorem measurable_probability_test_integral
    (b : X →ᵇ ℝ) (hb : ∀ x, 0 ≤ b x) :
    (∀ P : ProbabilityMeasure X, Integrable b (P : Measure X)) ∧
      Measurable (fun P : ProbabilityMeasure X => ∫ x, b x ∂(P : Measure X)) := by
  refine ⟨fun P => b.integrable _, ?_⟩
  simp_rw [(probability_test_integral_eq_lintegral b hb _).2]
  exact ((Measure.measurable_lintegral b.continuous.measurable.ennreal_ofReal).comp
    measurable_subtype_coe).ennreal_toReal

private theorem probability_test_integral_bound
    (b : X →ᵇ ℝ) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1) (P : ProbabilityMeasure X) :
    Integrable b (P : Measure X) ∧ ‖∫ x, b x ∂(P : Measure X)‖ ≤ 1 := by
  refine ⟨b.integrable _, ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => (hb x).1)]
  calc
    (∫ x, b x ∂(P : Measure X)) ≤ ∫ _ : X, (1 : ℝ) ∂(P : Measure X) :=
      integral_mono (b.integrable _) (integrable_const _) fun x => (hb x).2
    _ = 1 := by simp only [integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul]

omit [MetricSpace X] [BorelSpace X] in
private theorem probability_lintegral_apply
    (η : Measure Ω) [IsFiniteMeasure η]
    (ν : Ω → ProbabilityMeasure X) (hν : Measurable ν)
    (A : Set X) (hA : MeasurableSet A) :
    Integrable (fun ω => (ν ω : Measure X).real A) η ∧
      (∫⁻ ω, (ν ω : Measure X) A ∂η) =
        ENNReal.ofReal (∫ ω, (ν ω : Measure X).real A ∂η) := by
  have hm : Measurable (fun ω => (ν ω : Measure X).real A) := ((Measure.measurable_coe hA).comp
    (measurable_subtype_coe.comp hν)).ennreal_toReal
  have hi : Integrable (fun ω => (ν ω : Measure X).real A) η := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  refine ⟨hi, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => measureReal_nonneg)]
  apply lintegral_congr
  intro ω
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

omit [MetricSpace X] [BorelSpace X] in
/-- Evaluation martingales have a common mean probability law, as used in `1to1`. -/
theorem probability_martingale_exists_mean
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (ν : ℕ → Ω → ProbabilityMeasure X)
    (hν : ∀ n, Measurable[F n] (ν n))
    (hM : ∀ A, MeasurableSet A →
      Martingale (fun n ω => (ν n ω : Measure X).real A) F μ) :
    ∃ P : ProbabilityMeasure X, ∀ n A, MeasurableSet A →
      Integrable (fun ω => (ν n ω : Measure X).real A) μ ∧
      (∫ ω, (ν n ω : Measure X).real A ∂μ) = (P : Measure X).real A := by
  have hm : ∀ n, Measurable (fun ω => (ν n ω : Measure X)) :=
    fun n => measurable_subtype_coe.comp ((hν n).mono (F.le n) le_rfl)
  let P := μ.bind (fun ω => (ν 0 ω : Measure X))
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_bind (hm 0).aemeasurable (ae_of_all _ fun _ => inferInstance)
  refine ⟨⟨P, inferInstance⟩, fun n A hA => ⟨(hM A hA).integrable n, ?_⟩⟩
  -- The martingale identity on the whole space fixes every mean evaluation.
  have heq := (hM A hA).setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
  simp only [Measure.restrict_univ] at heq
  change _ = (P A).toReal
  rw [Measure.bind_apply hA (hm 0).aemeasurable,
    (probability_lintegral_apply μ (ν 0) ((hν 0).mono (F.le 0) le_rfl) A hA).2,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => measureReal_nonneg)]
  exact heq.symm

/-- Bounded nonnegative continuous tests of evaluation martingales are martingales.
This is the scalar test step in the proof of `1to1`. -/
theorem probability_martingale_test
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (ν : ℕ → Ω → ProbabilityMeasure X)
    (hν : ∀ n, Measurable[F n] (ν n))
    (hM : ∀ A, MeasurableSet A →
      Martingale (fun n ω => (ν n ω : Measure X).real A) F μ)
    (b : X →ᵇ ℝ) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1) :
    (∀ n ω, Integrable b (ν n ω : Measure X)) ∧
      Martingale (fun n ω => ∫ x, b x ∂(ν n ω : Measure X)) F μ := by
  refine ⟨fun n ω => b.integrable _, ?_⟩
  have hm : ∀ n, Measurable (fun ω => (ν n ω : Measure X)) :=
    fun n => measurable_subtype_coe.comp ((hν n).mono (F.le n) le_rfl)
  have htest := (measurable_probability_test_integral b (fun x => (hb x).1)).2
  apply martingale_of_setIntegral_eq_succ
  · exact fun n => (htest.comp (hν n)).stronglyMeasurable
  · intro n
    exact Integrable.mono' (integrable_const (1 : ℝ))
      ((htest.comp ((hν n).mono (F.le n) le_rfl)).aestronglyMeasurable)
      (ae_of_all _ fun ω => (probability_test_integral_bound b hb (ν n ω)).2)
  intro n s hs
  -- Integrating evaluations over a history event gives equal averaged measures.
  have heq : (μ.restrict s).bind (fun ω => (ν n ω : Measure X)) =
      (μ.restrict s).bind (fun ω => (ν (n + 1) ω : Measure X)) := by
    ext A hA
    rw [Measure.bind_apply hA (hm n).aemeasurable,
      Measure.bind_apply hA (hm (n + 1)).aemeasurable,
      (probability_lintegral_apply _ (ν n) ((hν n).mono (F.le n) le_rfl) A hA).2,
      (probability_lintegral_apply _ (ν (n + 1))
        ((hν (n + 1)).mono (F.le (n + 1)) le_rfl) A hA).2]
    exact congrArg ENNReal.ofReal ((hM A hA).setIntegral_eq (Nat.le_succ n) hs)
  -- Tonelli extends equality of averaged evaluations to the bounded test.
  have havg : ∀ k,
      (∫ ω in s, ∫ x, b x ∂(ν k ω : Measure X) ∂μ) =
        (∫⁻ x, ENNReal.ofReal (b x)
          ∂((μ.restrict s).bind (fun ω => (ν k ω : Measure X)))).toReal := by
    intro k
    rw [Measure.lintegral_bind (hm k).aemeasurable b.continuous.measurable.ennreal_ofReal.aemeasurable]
    simp_rw [(probability_test_integral_eq_lintegral b (fun x => (hb x).1) _).2]
    apply integral_toReal
    · exact ((Measure.measurable_lintegral b.continuous.measurable.ennreal_ofReal).comp
        (hm k)).aemeasurable
    · exact ae_of_all _ fun ω =>
        ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (hb x).1)).mp
          (b.integrable (ν k ω : Measure X)).2)
  rw [havg n, havg (n + 1), heq]

/-- Each bounded continuous test converges almost surely in the proof of `1to1`. -/
theorem probability_martingale_test_converges
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (ν : ℕ → Ω → ProbabilityMeasure X)
    (hν : ∀ n, Measurable[F n] (ν n))
    (hM : ∀ A, MeasurableSet A →
      Martingale (fun n ω => (ν n ω : Measure X).real A) F μ)
    (b : X →ᵇ ℝ) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1) :
    (∀ n ω, Integrable b (ν n ω : Measure X)) ∧
      ∀ᵐ ω ∂μ, ∃ c : ℝ,
        Tendsto (fun n => ∫ x, b x ∂(ν n ω : Measure X)) atTop (𝓝 c) := by
  obtain ⟨hi, hmart⟩ := probability_martingale_test μ F ν hν hM b hb
  refine ⟨hi, ?_⟩
  -- The unit bound supplies the L1 bound for scalar martingale convergence.
  apply hmart.submartingale.exists_ae_tendsto_of_bdd (R := 1)
  intro n
  simpa only [measure_univ, ENNReal.one_rpow, ENNReal.ofReal_one, one_mul,
    ENNReal.coe_one] using
    eLpNorm_le_of_ae_bound (p := 1) (hmart.integrable n).1
      (ae_of_all _ fun ω => (probability_test_integral_bound b hb (ν n ω)).2)

end ScalarTests

variable {Ω X : Type*} [mΩ : MeasurableSpace Ω]
variable [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
variable [BorelSpace X] [PolishSpace X] [Nonempty X]

omit [CompleteSpace X] [Nonempty X] in
private theorem probability_sequence_exists_limit
    (ν : ℕ → ProbabilityMeasure X)
    (htight : IsTightMeasureSet (range (fun n => (ν n : Measure X))))
    (h : ℕ → X →ᵇ ℝ)
    (htests : (∀ j (P : ProbabilityMeasure X), Integrable (h j) (P : Measure X)) ∧
      ∀ P Q : ProbabilityMeasure X,
        (∀ j, ∫ x, h j x ∂(P : Measure X) =
          ∫ x, h j x ∂(Q : Measure X)) → P = Q)
    (hlim : ∀ j, ∃ c : ℝ,
      Tendsto (fun n => ∫ x, h j x ∂(ν n : Measure X)) atTop (𝓝 c)) :
    ∃ P : ProbabilityMeasure X, Tendsto ν atTop (𝓝 P) := by
  -- Prokhorov gives a compact weak closure and a convergent subsequence.
  have hc : IsCompact (closure (range ν)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext M
    simp only [mem_ofPred_eq, mem_range, exists_exists_eq_and]
  obtain ⟨P, _, φ, hφ, hP⟩ := hc.tendsto_subseq fun n => subset_closure (mem_range_self n)
  refine ⟨P, hc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (mem_range_self n)) ?_⟩
  intro Q _ hQ
  -- Every other subsequential limit has the same determining test values.
  obtain ⟨ψ, hψ, hQψ⟩ := hQ.tendsto_subseq
  apply htests.2
  intro j
  obtain ⟨c, hj⟩ := hlim j
  have hcont := ProbabilityMeasure.continuous_integral_boundedContinuousFunction (h j)
  have hPc : (∫ x, h j x ∂(P : Measure X)) = c :=
    tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hP) (hj.comp hφ.tendsto_atTop)
  have hQc : (∫ x, h j x ∂(Q : Measure X)) = c :=
    tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hQψ) (hj.comp hψ.tendsto_atTop)
  exact hQc.trans hPc.symm

omit [CompleteSpace X] [Nonempty X] in
private theorem probability_martingale_ae_exists_limit
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (ν : ℕ → Ω → ProbabilityMeasure X)
    (hν : ∀ n, Measurable[F n] (ν n))
    (hM : ∀ A, MeasurableSet A →
      Martingale (fun n ω => (ν n ω : Measure X).real A) F μ)
    (htight : ∀ᵐ ω ∂μ,
      IsTightMeasureSet (range (fun n => (ν n ω : Measure X)))) :
    ∀ᵐ ω ∂μ, ∃ P : ProbabilityMeasure X,
      Tendsto (fun n => ν n ω) atTop (𝓝 P) := by
  obtain ⟨h, hb, hi, hdet⟩ := exists_countable_probability_tests (X := X)
  -- Scalar convergence holds simultaneously on the countable determining family.
  have htests := ae_all_iff.mpr fun j =>
    (probability_martingale_test_converges μ F ν hν hM (h j) (hb j)).2
  filter_upwards [htight, htests] with ω hω hωtests
  exact probability_sequence_exists_limit (fun n => ν n ω) hω h ⟨hi, hdet⟩ hωtests

/-- Probability-valued evaluation martingales have a measurable weak limit on the joined field.
This is the integer-time weak-limit step in `1to1` and `def-mu`. -/
theorem probability_martingale_limit
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ)
    (ν : ℕ → Ω → ProbabilityMeasure X)
    (hν : ∀ n, Measurable[F n] (ν n))
    (hM : ∀ A, MeasurableSet A →
      Martingale (fun n ω => (ν n ω : Measure X).real A) F μ) :
    ∃ «ν∞» : Ω → ProbabilityMeasure X,
      Measurable[⨆ n, F n] «ν∞» ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => ν n ω) atTop (𝓝 («ν∞» ω)) := by
  -- Work on the joined field so that the measurable version has the required domain field.
  have hle : (⨆ n, F n) ≤ mΩ := iSup_le F.le
  let G : Filtration ℕ (⨆ n, F n) :=
    ⟨fun n => F n, F.mono', fun n => le_iSup (fun n => F n) n⟩
  let η := μ.trim hle
  have : IsProbabilityMeasure η :=
    ⟨by rw [trim_measurableSet_eq hle MeasurableSet.univ, measure_univ]⟩
  have hMη : ∀ A, MeasurableSet A →
      Martingale (fun n ω => (ν n ω : Measure X).real A) G η := by
    intro A hA
    have hadp := (hM A hA).stronglyAdapted
    apply martingale_of_setIntegral_eq_succ
    · exact hadp
    · intro n
      exact ((hM A hA).integrable n).trim hle ((hadp n).mono (G.le n))
    intro n s hs
    have hs' : MeasurableSet[⨆ n, F n] s := (G.le n) _ hs
    rw [← setIntegral_trim hle ((hadp n).mono (G.le n)) hs',
      ← setIntegral_trim hle ((hadp (n + 1)).mono (G.le (n + 1))) hs']
    exact (hM A hA).setIntegral_eq (Nat.le_succ n) hs
  -- The common mean law also supplies tightness for the trimmed measure.
  obtain ⟨P, hmean⟩ := probability_martingale_exists_mean
    (mΩ := ⨆ n, F n) η G ν hν hMη
  have htightη := probability_martingale_tight
    (mΩ := ⨆ n, F n) η G ν hν hMη P hmean
  have hconvη := probability_martingale_ae_exists_limit
    (mΩ := ⨆ n, F n) η G ν hν hMη htightη
  -- The weak Borel bridge permits the measurable sequential-limit theorem.
  have hversion : ∃ «ν∞» : Ω → ProbabilityMeasure X,
      Measurable[⨆ n, F n] «ν∞» ∧
      ∀ᵐ ω ∂η, Tendsto (fun n => ν n ω) atTop (𝓝 («ν∞» ω)) := by
    let : MeasurableSpace Ω := ⨆ n, F n
    let : BorelSpace (ProbabilityMeasure X) := ⟨probabilityMeasure_borel_eq⟩
    exact measurable_limit_of_tendsto_metrizable_ae
      (fun n => ((hν n).mono (G.le n) le_rfl).aemeasurable) hconvη
  obtain ⟨«ν∞», hmeas, hlim⟩ := hversion
  refine ⟨«ν∞», hmeas, ?_⟩
  exact ae_of_ae_trim hle hlim

end PathLaws
