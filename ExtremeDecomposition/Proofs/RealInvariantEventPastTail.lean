module

public import ExtremeDecomposition.Proofs.RealInvariantEventPastTailAux
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryMarkovLaws
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.IsAEInvariantRealFlowEvent
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology symmDiff

namespace ExtremeDecomposition

/-- Dynkin Theorem 12.1, DY-A2: an event invariant almost surely under every real
shift has an almost surely equal representative in the raw past tail field. -/
theorem realTime_aeInvariant_has_pastTail_representative {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) (P : realTimeStationaryMarkovLaws p)
    (A : Set (ProcessPath (fun _ : ℝ => E)))
    (hA : IsAEInvariantRealFlowEvent realTimeShift P.val A) :
    ∃ B : Set (ProcessPath (fun _ : ℝ => E)),
      MeasurableSet[realTimeTailField E] B ∧
        ∀ᵐ ω ∂(P.val : Measure _), ω ∈ A ↔ ω ∈ B := by
  classical
  -- Approximate the event by finite-coordinate events with summable errors.
  have happ (n : ℕ) := exists_cylinder_symmDiff_lt P.val A hA.1
    ((2 : ℝ)⁻¹ ^ n) (pow_pos (by norm_num) n)
  choose s C hC herr using happ
  -- Move the nth approximation before the cutoff -n.
  choose t ht using fun n => exists_shift_cylinder_measurable_past
    (s n) (C n) (hC n) (-(n : ℝ))
  let D (n : ℕ) := realTimeShift (t n) ⁻¹' cylinder (s n) (C n)
  have hpres (n : ℕ) := P.property.2 (t n)
  have herror (n : ℕ) : (P.val : Measure _) (A ∆ D n) ≤
      (2⁻¹ : ℝ≥0∞) ^ n := by
    -- Invariance replaces A by its translated preimage; stationarity preserves mass.
    have heq : A ∆ D n =ᵐ[(P.val : Measure _)]
        realTimeShift (t n) ⁻¹' (A ∆ cylinder (s n) (C n)) := by
      filter_upwards [hA.2 (t n)] with ω hω
      simp only [D, mem_symmDiff, mem_preimage]
      simp only [hω]
    rw [measure_congr heq, (hpres n).measure_preimage
      (hA.1.symmDiff ((hC n).cylinder (s n))).nullMeasurableSet]
    simpa only [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
      using (herr n).le
  -- Borel–Cantelli makes the translated approximations eventually agree with A.
  have hsum : (∑' n, (P.val : Measure _) (A ∆ D n)) ≠ ∞ := by
    apply ne_of_lt
    calc
      (∑' n, (P.val : Measure _) (A ∆ D n)) ≤ ∑' n, (2⁻¹ : ℝ≥0∞) ^ n :=
        ENNReal.tsum_le_tsum herror
      _ < ∞ := by rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_lt_top
  have hevent := ae_eventually_notMem hsum
  refine ⟨limsup D atTop, ?_, ?_⟩
  · -- Removing any finite initial segment places the limsup in every past field.
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro r
    obtain ⟨N, hN⟩ := exists_nat_ge (-r)
    rw [← limsup_nat_add D N, limsup_eq_iInf_iSup_of_nat]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iUnion
    intro j
    apply MeasurableSet.iUnion
    intro _
    have hcut : -((j + N : ℕ) : ℝ) ≤ r := by
      push_cast
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hfield : pastLE (fun _ : ℝ => E) (-((j + N : ℕ) : ℝ)) ≤
        pastLE (fun _ : ℝ => E) r := by
      apply iSup_le
      intro u
      exact le_iSup_of_le (⟨u.val, le_trans u.property hcut⟩ : Set.Iic r) le_rfl
    exact hfield _ (ht (j + N))
  · filter_upwards [hevent] with ω hω
    -- Eventual agreement identifies membership in the limsup pointwise.
    rw [mem_limsup_iff_frequently_mem]
    have heq : ∀ᶠ n in atTop, (ω ∈ D n ↔ ω ∈ A) := by
      filter_upwards [hω] with n hn
      simp only [mem_symmDiff] at hn
      tauto
    exact ((Filter.frequently_congr heq).trans frequently_const).symm

end ExtremeDecomposition

end
