module

public import PathLaws.Measure.ProbabilityWeakBorel
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Doob bounds and pathwise tightness for probability-valued martingales, used in `1to1`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PathLaws

/-- Doob's inequality over all natural times, used for compact complements in `1to1`. -/
theorem martingale_measure_exists_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Filtration ℕ mΩ) (f : ℕ → Ω → ℝ)
    (hf : Martingale f F μ) (hpos : ∀ n ω, 0 ≤ f n ω)
    (a : ℝ≥0) (c : ℝ) (hmean : ∀ n, Integrable (f n) μ ∧ (∫ ω, f n ω ∂μ) = c) :
    (a : ℝ≥0∞) * μ {ω | ∃ n, (a : ℝ) ≤ f n ω} ≤ ENNReal.ofReal c := by
  classical
  -- Apply the finite-horizon maximal inequality to each initial time interval.
  let E : ℕ → Set Ω := fun N => {ω | ∃ n ≤ N, (a : ℝ) ≤ f n ω}
  have hmono : Monotone E := by
    intro N M hNM ω
    rintro ⟨n, hn, ha⟩
    exact ⟨n, hn.trans hNM, ha⟩
  have hfinite : ∀ N, (a : ℝ≥0∞) * μ (E N) ≤ ENNReal.ofReal c := by
    intro N
    have hsub : E N ⊆ {ω | (a : ℝ) ≤
        (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun n => f n ω)} := by
      rintro ω ⟨n, hn, ha⟩
      exact ha.trans (Finset.le_sup' (fun n => f n ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
    calc
      (a : ℝ≥0∞) * μ (E N) ≤ (a : ℝ≥0∞) * μ {ω | (a : ℝ) ≤
          (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun n => f n ω)} :=
        mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ ≤ ENNReal.ofReal (∫ ω in {ω | (a : ℝ) ≤
          (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun n => f n ω)},
          f N ω ∂μ) := maximal_ineq hf.submartingale hpos N
      _ ≤ ENNReal.ofReal (∫ ω, f N ω ∂μ) :=
        ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hmean N).1
          (Filter.Eventually.of_forall (hpos N)))
      _ = ENNReal.ofReal c := by rw [(hmean N).2]
  -- Increasing unions extend the finite-horizon bound to all natural times.
  have hE : {ω | ∃ n, (a : ℝ) ≤ f n ω} = ⋃ N, E N := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, E]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩, fun ⟨_, n, _, hn⟩ => ⟨n, hn⟩⟩
  rw [hE, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le hfinite

variable {Ω X : Type*} [mΩ : MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Probability-valued evaluation martingales are pathwise tight, as used in `1to1`. -/
theorem probability_martingale_tight
    [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
    [BorelSpace X] [PolishSpace X] [Nonempty X]
    (F : Filtration ℕ mΩ)
    (ν : ℕ → Ω → ProbabilityMeasure X)
    (hν : ∀ n, Measurable[F n] (ν n))
    (hM : ∀ A, MeasurableSet A →
      Martingale (fun n ω => (ν n ω : Measure X).real A) F μ)
    (P : ProbabilityMeasure X)
    (hmean : ∀ n A, MeasurableSet A →
      Integrable (fun ω => (ν n ω : Measure X).real A) μ ∧
      (∫ ω, (ν n ω : Measure X).real A ∂μ) = (P : Measure X).real A) :
    ∀ᵐ ω ∂μ,
      IsTightMeasureSet (Set.range (fun n => (ν n ω : Measure X))) := by
  classical
  -- Tightness of the mean law supplies compact sets with quadratically small tails.
  let a : ℕ → ℝ≥0 := fun m => (2⁻¹) ^ m
  have ha : ∀ m, 0 < a m := fun m => pow_pos (by norm_num) m
  have hcompact : ∀ m, ∃ K : Set X, IsCompact K ∧
      (P : Measure X) Kᶜ ≤ (a m : ℝ≥0∞) * a m := by
    intro m
    obtain ⟨K, hK, hPK⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := (P : Measure X)))
        ((a m : ℝ≥0∞) * a m) (by positivity)
    exact ⟨K, hK, hPK _ (mem_singleton _)⟩
  choose K hK hPK using hcompact
  let E : ℕ → Set Ω := fun m =>
    {ω | ∃ n, (a m : ℝ) ≤ (ν n ω : Measure X).real (K m)ᶜ}
  -- Doob's inequality controls the event that any time has a large complement mass.
  have hE : ∀ m, μ (E m) ≤ (a m : ℝ≥0∞) := by
    intro m
    have hmart : Martingale
        (fun n ω => (ν n ω : Measure X).real (K m)ᶜ) F μ := by
      refine ⟨fun n => ?_, (hM _ (hK m).measurableSet.compl).2⟩
      exact (((Measure.measurable_coe (hK m).measurableSet.compl).comp
        (measurable_subtype_coe.comp (hν n))).ennreal_toReal).stronglyMeasurable
    have hbound := martingale_measure_exists_le μ F
      (fun n ω => (ν n ω : Measure X).real (K m)ᶜ)
      hmart
      (fun _ _ => ENNReal.toReal_nonneg) (a m)
      ((P : Measure X).real (K m)ᶜ)
      (fun n => hmean n _ (hK m).measurableSet.compl)
    rw [ofReal_measureReal] at hbound
    have hmul : (a m : ℝ≥0∞) * μ (E m) ≤
        (a m : ℝ≥0∞) * a m := hbound.trans (hPK m)
    exact (ENNReal.mul_le_mul_iff_right
      (ENNReal.coe_ne_zero.mpr (ha m).ne') (by finiteness)).mp hmul
  -- Borel–Cantelli leaves only finitely many bad compact sets on almost every path.
  have hsum : (∑' m, μ (E m)) ≠ ∞ := by
    apply ne_top_of_le_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    calc
      (∑' m, μ (E m)) ≤ ∑' m, (a m : ℝ≥0∞) := ENNReal.tsum_le_tsum hE
      _ = 2 := by
        simpa only [a, ENNReal.coe_pow, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
          ENNReal.coe_two] using
          ENNReal.tsum_geometric_two
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  -- Arbitrarily late good compact sets give uniform tightness over every time.
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  have hatop : Tendsto (fun m => (a m : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa only [a, ENNReal.coe_pow, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_two] using
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)
  obtain ⟨m, hm, hmε⟩ := (hω.and (hatop.eventually (gt_mem_nhds hε))).exists
  refine ⟨K m, hK m, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hreal : (ν n ω : Measure X).real (K m)ᶜ < (a m : ℝ) :=
    lt_of_not_ge (fun h => hm ⟨n, h⟩)
  have hle : (ν n ω : Measure X) (K m)ᶜ ≤ (a m : ℝ≥0∞) := by
    rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_le_ofReal hreal.le).trans_eq (by simp)
  exact hle.trans hmε.le

end PathLaws
