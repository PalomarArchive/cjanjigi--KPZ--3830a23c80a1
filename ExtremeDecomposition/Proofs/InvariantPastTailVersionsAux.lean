module

public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryTailField
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.IntegerShift
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology symmDiff

namespace ExtremeDecomposition

private theorem integer_past_le {E : Type*} [MeasurableSpace E] (r : ℤ) :
    pastLE (fun _ : ℤ => E) r ≤ (inferInstance : MeasurableSpace (ℤ → E)) := by
  apply iSup_le
  intro s
  exact measurable_iff_comap_le.mp (measurable_pi_apply s.val)

/-- Dynkin §12.1: every integer shift preserves measurability in the raw past tail. -/
theorem integerShift_measurable_stationaryTail {E : Type*} [MeasurableSpace E] (k : ℤ) :
    @Measurable (ℤ → E) (ℤ → E) (stationaryTailField E) (stationaryTailField E)
      (integerShift k) := by
  -- A coordinate before r shifts to a coordinate before r + k.
  have hpast (r : ℤ) : @Measurable (ℤ → E) (ℤ → E)
      (pastLE (fun _ : ℤ => E) (r + k)) (pastLE (fun _ : ℤ => E) r)
      (integerShift k) := by
    rw [measurable_iff_comap_le]
    unfold pastLE coordinateField
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro s
    rw [MeasurableSpace.comap_comp]
    have hs : s.val + k ≤ r + k := by have := s.property; change s.val ≤ r at this; omega
    exact le_iSup_of_le (⟨s.val + k, hs⟩ : Set.Iic (r + k)) le_rfl
  -- Reindex the cutoffs in the intersection.
  intro A hA
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro r
  have h := hpast (r - k) (MeasurableSpace.measurableSet_iInf.mp hA (r - k))
  have hr : r - k + k = r := by omega
  rw [hr] at h
  exact h

private theorem exists_integer_cylinder_approx {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℤ → E)) (A : Set (ℤ → E)) (hA : MeasurableSet A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (C : Set (∀ _ : s, E)), MeasurableSet C ∧
      (P : Measure (ℤ → E)) (A ∆ cylinder s C) < ENNReal.ofReal ε := by
  -- Finite-coordinate events form a generating algebra of the product field.
  have halg : IsSetAlgebra (measurableCylinders (fun _ : ℤ => E)) :=
    ⟨empty_mem_measurableCylinders _, fun _ h => compl_mem_measurableCylinders h,
      fun _ _ h k => union_mem_measurableCylinders h k⟩
  have hdense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite
    (P : Measure (ℤ → E)) halg generateFrom_measurableCylinders.symm
  obtain ⟨D, hD, herr⟩ := hdense.approx A hA (measure_ne_top _ _) ε hε
  obtain ⟨s, C, hC, rfl⟩ := (mem_measurableCylinders D).mp hD
  exact ⟨s, C, hC, herr⟩

private theorem exists_integer_shift_cylinder_past {E : Type*} [MeasurableSpace E]
    (s : Finset ℤ) (C : Set (∀ _ : s, E)) (hC : MeasurableSet C) (r : ℤ) :
    ∃ k : ℤ, MeasurableSet[pastLE (fun _ : ℤ => E) r]
      (integerShift k ⁻¹' cylinder s C) := by
  classical
  -- A finite support has an upper bound even when it is empty.
  obtain ⟨b, hb⟩ := s.finite_toSet.bddAbove
  refine ⟨r - b, ?_⟩
  let : MeasurableSpace (ℤ → E) := pastLE (fun _ : ℤ => E) r
  have hcoord (u : s) : @Measurable (ℤ → E) E
      (pastLE (fun _ : ℤ => E) r) inferInstance (fun ω => ω (u.val + (r - b))) := by
    have hu : u.val + (r - b) ≤ r := by have := hb u.property; omega
    exact measurable_iff_comap_le.mpr (le_iSup_of_le
      (⟨u.val + (r - b), hu⟩ : Set.Iic r) le_rfl)
  exact hC.preimage (Measurable.of_eval hcoord)

/-- Dynkin §12, discrete invariant-field comparison: an invariant indicator has
a measurable version in every past field, by finite-coordinate approximation in L¹. -/
theorem invariant_indicator_aestronglyMeasurable_past {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℤ → E))
    (hP : ∀ k : ℤ, MeasurePreserving (integerShift k) (P : Measure (ℤ → E))
      (P : Measure (ℤ → E)))
    (A : Set (ℤ → E)) (hA : MeasurableSet A)
    (hinv : ∀ k : ℤ, integerShift k ⁻¹' A = A) (r : ℤ) :
    AEStronglyMeasurable[pastLE (fun _ : ℤ => E) r]
      (A.indicator (fun _ => (1 : ℝ))) (P : Measure (ℤ → E)) := by
  classical
  -- Approximate the indicator in L¹ by finite-coordinate indicators.
  have happ (n : ℕ) := exists_integer_cylinder_approx P A hA
    ((2 : ℝ)⁻¹ ^ n) (pow_pos (by norm_num) n)
  choose s C hC herr using happ
  -- Move each finite support before the fixed cutoff r.
  choose k hk using fun n => exists_integer_shift_cylinder_past (s n) (C n) (hC n) r
  let D (n : ℕ) := integerShift (k n) ⁻¹' cylinder (s n) (C n)
  have hD (n : ℕ) : MeasurableSet (D n) := integer_past_le r _ (hk n)
  have herror (n : ℕ) : (P : Measure (ℤ → E)) (D n ∆ A) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    -- Invariance and stationarity leave the approximation error unchanged.
    rw [symmDiff_comm (D n) A, ← hinv (k n), ← preimage_symmDiff,
      (hP (k n)).measure_preimage (hA.symmDiff ((hC n).cylinder (s n))).nullMeasurableSet]
    simpa only [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
      using (herr n).le
  have hpow : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hzero : Tendsto (fun n => (P : Measure (ℤ → E)) (D n ∆ A)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ => bot_le) herror
  have hL1 := tendsto_indicatorConstLp_set (μ := (P : Measure (ℤ → E))) (p := 1) (hs := hA)
    (hμs := measure_ne_top _ _) (c := (1 : ℝ)) (ht := hD)
    (hμt := fun n => measure_ne_top _ (D n)) ENNReal.one_ne_top hzero
  -- The measurable subspace of L¹ is closed, so its limit has a past version.
  have hclosed := isClosed_aestronglyMeasurable (F := ℝ) (p := 1)
    (μ := (P : Measure (ℤ → E))) (integer_past_le r)
  have hmem : AEStronglyMeasurable[pastLE (fun _ : ℤ => E) r]
      (indicatorConstLp (μ := (P : Measure (ℤ → E))) 1 hA (measure_ne_top _ _) (1 : ℝ))
      (P : Measure (ℤ → E)) := by
    apply hclosed.mem_of_tendsto hL1
    exact Filter.Eventually.of_forall fun n =>
      mem_lpMeas_indicatorConstLp (𝕜 := ℝ) (integer_past_le r) (hk n) (measure_ne_top _ _)
  exact hmem.congr indicatorConstLp_coeFn

end ExtremeDecomposition

end
