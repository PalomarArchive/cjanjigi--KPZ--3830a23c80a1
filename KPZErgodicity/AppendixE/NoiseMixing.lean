module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseNoiseField
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseIsMixingOn
public import PathLaws.Measure.IncreasingFieldApproximation
public import Mathlib.MeasureTheory.Measure.Real

/-! Mixing of the noise field from independent separated slabs (`syn=>uniq`). -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal symmDiff

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓]

/-- Mixing of the full noise field follows by bounded-slab approximation
and independence of separated slabs (`app:RDS`, `syn=>uniq`). -/
theorem WhiteNoiseBase.noiseField_is_mixing_on (B : WhiteNoiseBase 𝔓) :
    B.is_mixing_on ⟨B.noiseField, B.slab_le ⊥ ⊤⟩ := by
  intro A hA C hC
  have hAm : MeasurableSet A := B.slab_le ⊥ ⊤ A hA
  have hCm : MeasurableSet C := B.slab_le ⊥ ⊤ C hC
  let F := fun n : ℕ => B.slab (-(n : EReal)) n
  have hF : Monotone F := by
    intro n k hnk
    apply B.slab_mono
    · simp only [← EReal.coe_natCast, ← EReal.coe_neg, EReal.coe_le_coe_iff]
      exact neg_le_neg (by exact_mod_cast hnk)
    · exact_mod_cast hnk
  have hle : ∀ n, F n ≤ mΩ := fun n => B.slab_le _ _
  have hAj : MeasurableSet[⨆ n, F n] A := by
    rw [show (⨆ n, F n) = B.noiseField from B.noise_exhaustion]
    exact hA
  have hCj : MeasurableSet[⨆ n, F n] C := by
    rw [show (⨆ n, F n) = B.noiseField from B.noise_exhaustion]
    exact hC
  -- Work with real probabilities to control the approximation errors.
  apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  simp only [ENNReal.toReal_mul]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n, A', hA', heA⟩ := PathLaws.approximate_increasing_fields
    𝔓 F hF hle A hAj (ENNReal.ofReal_pos.mpr (show 0 < ε / 8 by positivity))
  obtain ⟨k, C', hC', heC⟩ := PathLaws.approximate_increasing_fields
    𝔓 F hF hle C hCj (ENNReal.ofReal_pos.mpr (show 0 < ε / 8 by positivity))
  have hA'm : MeasurableSet A' := hle n A' hA'
  have hC'm : MeasurableSet C' := hle k C' hC'
  have heAr : 𝔓.real (A ∆ A') < ε / 8 := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr heA
    simpa only [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ ε / 8 by positivity)] using h
  have heCr : 𝔓.real (C ∆ C') < ε / 8 := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr heC
    simpa only [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ ε / 8 by positivity)] using h
  refine ⟨(n : ℝ) + k, ?_⟩
  intro u hu
  let D := B.theta u ⁻¹' C
  let D' := B.theta u ⁻¹' C'
  have hDm : MeasurableSet D := (B.measure_preserving u).measurable hCm
  have hD'm : MeasurableSet D' := (B.measure_preserving u).measurable hC'm
  -- The first window is in the past of n, the translated second in its future.
  have hpast : MeasurableSet[B.slab ⊥ (n : EReal)] A' :=
    B.slab_mono _ _ _ _ bot_le le_rfl A' hA'
  have hfuture : MeasurableSet[B.slab (n : EReal) ⊤] D' := by
    have hd : MeasurableSet[MeasurableSpace.comap (B.theta u) (F k)] D' :=
      ⟨C', hC', rfl⟩
    rw [show MeasurableSpace.comap (B.theta u) (F k) =
      B.slab (-(k : EReal) + u) ((k : EReal) + u) from B.slab_shift u _ _] at hd
    apply B.slab_mono _ _ _ _ _ le_top D' hd
    simp only [← EReal.coe_natCast, ← EReal.coe_neg, ← EReal.coe_add]
    exact_mod_cast (show (n : ℝ) ≤ -(k : ℝ) + u by linarith)
  have hind : 𝔓.real (A' ∩ D') = 𝔓.real A' * 𝔓.real C' := by
    have hi := ((B.independent n).indepSet_of_measurableSet hpast hfuture).measure_inter_eq_mul
    have hr := congrArg ENNReal.toReal hi
    simp only [ENNReal.toReal_mul] at hr
    change 𝔓.real (A' ∩ D') = 𝔓.real A' * 𝔓.real D' at hr
    rw [(B.measure_preserving u).measureReal_preimage hC'm.nullMeasurableSet] at hr
    exact hr
  -- Preservation carries the second approximation error through the shift.
  have herror : 𝔓.real (D ∆ D') = 𝔓.real (C ∆ C') :=
    (B.measure_preserving u).measureReal_preimage (hCm.symmDiff hC'm).nullMeasurableSet
  have hsub : (A ∩ D) ∆ (A' ∩ D') ⊆ (A ∆ A') ∪ (D ∆ D') := by
    intro ω hω
    simp only [mem_symmDiff, mem_inter_iff, mem_union] at *
    tauto
  have herr : 𝔓.real ((A ∩ D) ∆ (A' ∩ D')) ≤
      𝔓.real (A ∆ A') + 𝔓.real (C ∆ C') := by
    calc
      _ ≤ 𝔓.real ((A ∆ A') ∪ (D ∆ D')) := measureReal_mono hsub
      _ ≤ 𝔓.real (A ∆ A') + 𝔓.real (D ∆ D') := measureReal_union_le _ _
      _ = _ := by rw [herror]
  have hfirst := abs_measureReal_sub_le_measureReal_symmDiff (μ := 𝔓)
    (hAm.inter hDm).nullMeasurableSet (hA'm.inter hD'm).nullMeasurableSet
  rw [hind] at hfirst
  have hsecond := abs_measureReal_sub_le_measureReal_symmDiff (μ := 𝔓)
    hAm.nullMeasurableSet hA'm.nullMeasurableSet
  have hthird := abs_measureReal_sub_le_measureReal_symmDiff (μ := 𝔓)
    hCm.nullMeasurableSet hC'm.nullMeasurableSet
  have hprod : |𝔓.real A * 𝔓.real C - 𝔓.real A' * 𝔓.real C'| ≤
      𝔓.real (A ∆ A') + 𝔓.real (C ∆ C') := by
    have ha0 := measureReal_nonneg (μ := 𝔓) (s := A)
    have ha1 : 𝔓.real A ≤ 1 := measureReal_le_one
    have hc0 := measureReal_nonneg (μ := 𝔓) (s := C')
    have hc1 : 𝔓.real C' ≤ 1 := measureReal_le_one
    calc
      _ = |𝔓.real A * (𝔓.real C - 𝔓.real C') +
          (𝔓.real A - 𝔓.real A') * 𝔓.real C'| := by congr 1; ring
      _ ≤ |𝔓.real A * (𝔓.real C - 𝔓.real C')| +
          |(𝔓.real A - 𝔓.real A') * 𝔓.real C'| := abs_add_le _ _
      _ ≤ |𝔓.real C - 𝔓.real C'| + |𝔓.real A - 𝔓.real A'| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hc0]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha1)
          (mul_le_of_le_one_right (abs_nonneg _) hc1)
      _ ≤ _ := by linarith
  -- Both intersection and product errors vanish with the chosen tolerance.
  change dist (𝔓.real (A ∩ D)) (𝔓.real A * 𝔓.real C) < ε
  rw [Real.dist_eq]
  have ht := abs_sub_le (𝔓.real (A ∩ D)) (𝔓.real A' * 𝔓.real C')
    (𝔓.real A * 𝔓.real C)
  rw [abs_sub_comm (𝔓.real A' * 𝔓.real C')] at ht
  linarith

end KPZErgodicity.AppendixE
