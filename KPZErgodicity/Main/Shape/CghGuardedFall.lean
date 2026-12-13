module

public import KPZErgodicity.Main.Shape.CghFreeBridgeFall
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-! Conditional deterministic-interval fall transfers, CGH `p.locreg`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Closed-interval continuous paths form a standard Borel space by
`standardBorel_of_polish`. -/
theorem interval_standard_borel (l h : ℝ) :
    StandardBorelSpace C(Set.Icc l h, ℝ) := inferInstance

-- Compactness makes a fall at some time a closed joint condition.
private theorem measurable_joint_fall {l h : ℝ} {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (K : Set (Set.Icc l h)) (hK : IsClosed K)
    (f : Set.Icc l h → ℝ) (hf : Continuous f) (b : S → ℝ) (hb : Continuous b) :
    MeasurableSet {q : S × C(Set.Icc l h, ℝ) |
      ∃ u, u ∈ K ∧ q.2 u + f u ≤ b q.1} := by
  have hc : IsClosed {q : (S × C(Set.Icc l h, ℝ)) × Set.Icc l h |
      q.2 ∈ K ∧ q.1.2 q.2 + f q.2 ≤ b q.1.1} :=
    (hK.preimage continuous_snd).inter
      (isClosed_le ((continuous_eval.comp (continuous_snd.comp continuous_fst |>.prodMk continuous_snd)).add
        (hf.comp continuous_snd)) (hb.comp (continuous_fst.comp continuous_fst)))
  have hp := isClosedMap_fst_of_compactSpace _ hc
  convert hp.measurableSet using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right]

-- Integrate a joint event over a measurable exterior guard.
private theorem measure_joint_condDistrib
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    (P : Measure Ω) [IsFiniteMeasure P] (O : Ω → S) (V : Ω → T)
    (hO : Measurable O) (hV : Measurable V)
    (A : Set S) (hA : MeasurableSet A) (J : Set (S × T)) (hJ : MeasurableSet J) :
    P (O ⁻¹' A ∩ (fun ω => (O ω, V ω)) ⁻¹' J) =
      ∫⁻ ω in O ⁻¹' A, condDistrib V O P (O ω) (Prod.mk (O ω) ⁻¹' J) ∂P := by
  let K := condDistrib V O P
  have hm : Measurable (fun x => K x (Prod.mk x ⁻¹' J)) :=
    Kernel.measurable_kernel_prodMk_left hJ
  have hAJ : MeasurableSet ((A ×ˢ Set.univ) ∩ J) :=
    (hA.prod MeasurableSet.univ).inter hJ
  have heq : (fun ω => (O ω, V ω)) ⁻¹' ((A ×ˢ Set.univ) ∩ J) =
      O ⁻¹' A ∩ (fun ω => (O ω, V ω)) ⁻¹' J := by ext ω; simp
  -- Disintegrate the joint law of exterior and interval data over the exterior.
  rw [← heq, ← Measure.map_apply (hO.prodMk hV) hAJ,
    ← compProd_map_condDistrib hO.aemeasurable hV.aemeasurable,
    Measure.compProd_apply hAJ]
  -- The exterior guard turns the section indicator into an integral restriction.
  have hind : (fun x => K x (Prod.mk x ⁻¹' ((A ×ˢ Set.univ) ∩ J))) =
      A.indicator (fun x => K x (Prod.mk x ⁻¹' J)) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx, Set.preimage]
  rw [hind, lintegral_indicator hA, setLIntegral_map hA hm hO]

-- Integrate the conditional comparison and the guarded free-bridge estimate.
private theorem guarded_transfer {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    (P : Measure Ω) [IsProbabilityMeasure P] (O : Ω → S) (V : Ω → T)
    (hO : Measurable O) (hV : Measurable V) (A : Set S) (hA : MeasurableSet A)
    (J : Set (S × T)) (hJ : MeasurableSet J) (q : Ω → ℝ≥0∞) (c : ℝ≥0∞)
    (hcomp : ∀ᵐ ω ∂P, condDistrib V O P (O ω) (Prod.mk (O ω) ⁻¹' J) ≤ q ω)
    (hbound : ∀ ω, O ω ∈ A → q ω ≤ c) :
    P (O ⁻¹' A ∩ (fun ω => (O ω, V ω)) ⁻¹' J) ≤ c := by
  rw [measure_joint_condDistrib P O V hO hV A hA J hJ]
  -- Restrict the almost-everywhere conditional comparison to guarded exteriors.
  calc
    _ ≤ ∫⁻ _ in O ⁻¹' A, c ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hcomp, ae_restrict_mem (hO hA)] with ω hc ha
      exact hc.trans (hbound ω ha)
    -- Integrate the pointwise free-bridge bound over the guarded set.
    _ = c * P (O ⁻¹' A) := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ c := mul_le_of_le_one_right' (by simpa only [measure_univ] using (measure_mono (μ := P) (Set.subset_univ (O ⁻¹' A))))

/-- CGH `p.locreg`, deterministic forward conditional comparison and the
accepted `cgh_free_bridge_forward_fall_le` imply the guarded fall bound. -/
theorem cgh_guarded_forward_fall_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → C(ℝ, ℝ)) (hH : Measurable H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1 / 100)
    (s : ℝ) (hs : 4 ≤ s)
    (hcomp :
      let O := fun ω => ((H ω).restrict (Set.Iic (0 : ℝ)), (H ω).restrict (Set.Ici (2 : ℝ)))
      let V := fun ω => (H ω).restrict (Set.Icc (0 : ℝ) (2 : ℝ))
      ∀ᵐ ω ∂P, condDistrib V O P (O ω)
        {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
          p u + u.1 ^ 2 / 2 ≤ H ω 0 - s * Real.sqrt (a : ℝ) / 2} ≤
        (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) (H ω 0) (H ω 2) W : Measure C(Set.Icc (0 : ℝ) 2, ℝ))
        {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
          p u + u.1 ^ 2 / 2 ≤ H ω 0 - s * Real.sqrt (a : ℝ) / 2}) :
    P {ω | (H ω 0 ≤ s / 4 ∧ -s / 4 ≤ H ω 2 + 2) ∧
      ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
        H ω u.1 + u.1 ^ 2 / 2 ≤ H ω 0 - s * Real.sqrt (a : ℝ) / 2} ≤
      ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 32)) := by
  let O := fun ω => ((H ω).restrict (Set.Iic (0 : ℝ)), (H ω).restrict (Set.Ici (2 : ℝ)))
  let V := fun ω => (H ω).restrict (Set.Icc (0 : ℝ) (2 : ℝ))
  let z : Set.Iic (0 : ℝ) := ⟨0, le_rfl⟩
  let t : Set.Ici (2 : ℝ) := ⟨2, le_rfl⟩
  let A := {x : C(Set.Iic (0 : ℝ), ℝ) × C(Set.Ici (2 : ℝ), ℝ) |
    x.1 z ≤ s / 4 ∧ -s / 4 ≤ x.2 t + 2}
  let J := {q : (C(Set.Iic (0 : ℝ), ℝ) × C(Set.Ici (2 : ℝ), ℝ)) × C(Set.Icc (0 : ℝ) 2, ℝ) |
    ∃ u, u.1 ≤ (a : ℝ) ∧ q.2 u + u.1 ^ 2 / 2 ≤ q.1.1 z - s * Real.sqrt (a : ℝ) / 2}
  have hO : Measurable O := ((ContinuousMap.continuous_restrict _).measurable.comp hH).prodMk
    ((ContinuousMap.continuous_restrict _).measurable.comp hH)
  have hV : Measurable V := (ContinuousMap.continuous_restrict _).measurable.comp hH
  have hA : MeasurableSet A := (measurableSet_le ((ContinuousMap.measurable_eval z).comp measurable_fst) measurable_const).inter
    (measurableSet_le measurable_const (((ContinuousMap.measurable_eval t).comp measurable_snd).add_const 2))
  have hJ : MeasurableSet J := by
    let B := {q : ℝ × C(Set.Icc (0 : ℝ) 2, ℝ) |
      ∃ u, u.1 ≤ (a : ℝ) ∧ q.2 u + u.1 ^ 2 / 2 ≤ q.1 - s * Real.sqrt (a : ℝ) / 2}
    have hB : MeasurableSet B := measurable_joint_fall _
      (isClosed_le continuous_subtype_val continuous_const) (fun u => u.1 ^ 2 / 2)
      (by fun_prop) (fun x : ℝ => x - s * Real.sqrt (a : ℝ) / 2) (by fun_prop)
    exact (((ContinuousMap.measurable_eval z).comp measurable_fst.fst).prodMk measurable_snd) hB
  -- The exterior contains both endpoint guards and the literal threshold.
  apply guarded_transfer P O V hO hV A hA J hJ
    (fun ω => (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) (H ω 0) (H ω 2) W : Measure C(Set.Icc (0 : ℝ) 2, ℝ))
      {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
        p u + u.1 ^ 2 / 2 ≤ H ω 0 - s * Real.sqrt (a : ℝ) / 2}) _ hcomp
  intro ω hω
  exact cgh_free_bridge_forward_fall_le W hW a ha haSmall s (H ω 0) (H ω 2) hs hω.1 hω.2

/-- CGH `p.locreg`, deterministic reverse conditional comparison and the
accepted `cgh_free_bridge_reverse_fall_le` imply the guarded fall bound. -/
theorem cgh_guarded_reverse_fall_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → C(ℝ, ℝ)) (hH : Measurable H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1 / 100)
    (s : ℝ) (hs : 4 ≤ s)
    (hcomp :
      letI := interval_standard_borel ((a : ℝ) - 2) (a : ℝ)
      let O := fun ω => ((H ω).restrict (Set.Iic ((a : ℝ) - 2)), (H ω).restrict (Set.Ici (a : ℝ)))
      let V := fun ω => (H ω).restrict (Set.Icc ((a : ℝ) - 2) (a : ℝ))
      ∀ᵐ ω ∂P, condDistrib V O P (O ω)
        {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
          p u + u.1 ^ 2 / 2 ≤ H ω a + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2} ≤
        (PathLaws.brownianBridgeLaw (by linarith only : (a : ℝ) - 2 < (a : ℝ))
          (H ω ((a : ℝ) - 2)) (H ω a) W : Measure C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ))
        {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
          p u + u.1 ^ 2 / 2 ≤ H ω a + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2}) :
    P {ω | (-s / 4 ≤ H ω ((a : ℝ) - 2) + ((a : ℝ) - 2) ^ 2 / 2 ∧
      H ω a + (a : ℝ) ^ 2 / 2 ≤ s / 4) ∧
      ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
        H ω u.1 + u.1 ^ 2 / 2 ≤ H ω a + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2} ≤
      ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 32)) := by
  let _ : StandardBorelSpace C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ) := interval_standard_borel ((a : ℝ) - 2) (a : ℝ)
  let O := fun ω => ((H ω).restrict (Set.Iic ((a : ℝ) - 2)), (H ω).restrict (Set.Ici (a : ℝ)))
  let V := fun ω => (H ω).restrict (Set.Icc ((a : ℝ) - 2) (a : ℝ))
  let z : Set.Iic ((a : ℝ) - 2) := ⟨(a : ℝ) - 2, le_rfl⟩
  let t : Set.Ici (a : ℝ) := ⟨a, le_rfl⟩
  let A := {x : C(Set.Iic ((a : ℝ) - 2), ℝ) × C(Set.Ici (a : ℝ), ℝ) |
    -s / 4 ≤ x.1 z + ((a : ℝ) - 2) ^ 2 / 2 ∧ x.2 t + (a : ℝ) ^ 2 / 2 ≤ s / 4}
  let J := {q : (C(Set.Iic ((a : ℝ) - 2), ℝ) × C(Set.Ici (a : ℝ), ℝ)) ×
      C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ) |
    ∃ u, 0 ≤ u.1 ∧ q.2 u + u.1 ^ 2 / 2 ≤
      q.1.2 t + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2}
  have hO : Measurable O := ((ContinuousMap.continuous_restrict _).measurable.comp hH).prodMk
    ((ContinuousMap.continuous_restrict _).measurable.comp hH)
  have hV : Measurable V := (ContinuousMap.continuous_restrict _).measurable.comp hH
  have hA : MeasurableSet A := (measurableSet_le measurable_const
    (((ContinuousMap.measurable_eval z).comp measurable_fst).add_const _)).inter
    (measurableSet_le (((ContinuousMap.measurable_eval t).comp measurable_snd).add_const _) measurable_const)
  have hJ : MeasurableSet J := by
    let B := {q : ℝ × C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ) |
      ∃ u, 0 ≤ u.1 ∧ q.2 u + u.1 ^ 2 / 2 ≤
        q.1 + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2}
    have hB : MeasurableSet B := measurable_joint_fall _
      (isClosed_le continuous_const continuous_subtype_val) (fun u => u.1 ^ 2 / 2)
      (by fun_prop) (fun x : ℝ => x + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2) (by fun_prop)
    exact (((ContinuousMap.measurable_eval t).comp measurable_fst.snd).prodMk measurable_snd) hB
  -- The right exterior endpoint supplies the reverse threshold.
  apply guarded_transfer P O V hO hV A hA J hJ
    (fun ω => (PathLaws.brownianBridgeLaw (by linarith only : (a : ℝ) - 2 < (a : ℝ))
      (H ω ((a : ℝ) - 2)) (H ω a) W : Measure C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ))
      {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
        p u + u.1 ^ 2 / 2 ≤ H ω a + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2}) _ hcomp
  intro ω hω
  exact cgh_free_bridge_reverse_fall_le W hW a ha haSmall s (H ω ((a : ℝ) - 2)) (H ω a) hs hω.1 hω.2

/-- CGH `p.locreg`, deterministic forward conditional comparison and the
accepted `cgh_free_bridge_forward_full_width_fall_le` imply the guarded fall bound. -/
theorem cgh_guarded_forward_full_width_fall_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → C(ℝ, ℝ)) (hH : Measurable H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1)
    (s : ℝ) (hs : 32 ≤ s)
    (hcomp :
      let O := fun ω => ((H ω).restrict (Set.Iic (0 : ℝ)), (H ω).restrict (Set.Ici (2 : ℝ)))
      let V := fun ω => (H ω).restrict (Set.Icc (0 : ℝ) (2 : ℝ))
      ∀ᵐ ω ∂P, condDistrib V O P (O ω)
        {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
          p u + u.1 ^ 2 / 2 ≤ H ω 0 - 3 * s * Real.sqrt (a : ℝ) / 8} ≤
        (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) (H ω 0) (H ω 2) W : Measure C(Set.Icc (0 : ℝ) 2, ℝ))
        {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
          p u + u.1 ^ 2 / 2 ≤ H ω 0 - 3 * s * Real.sqrt (a : ℝ) / 8}) :
    P {ω | (H ω 0 ≤ s / 4 ∧ -s / 4 ≤ H ω 2 + 2) ∧
      ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
        H ω u.1 + u.1 ^ 2 / 2 ≤ H ω 0 - 3 * s * Real.sqrt (a : ℝ) / 8} ≤
      ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 2048)) := by
  let O := fun ω => ((H ω).restrict (Set.Iic (0 : ℝ)), (H ω).restrict (Set.Ici (2 : ℝ)))
  let V := fun ω => (H ω).restrict (Set.Icc (0 : ℝ) (2 : ℝ))
  let z : Set.Iic (0 : ℝ) := ⟨0, le_rfl⟩
  let t : Set.Ici (2 : ℝ) := ⟨2, le_rfl⟩
  let A := {x : C(Set.Iic (0 : ℝ), ℝ) × C(Set.Ici (2 : ℝ), ℝ) |
    x.1 z ≤ s / 4 ∧ -s / 4 ≤ x.2 t + 2}
  let J := {q : (C(Set.Iic (0 : ℝ), ℝ) × C(Set.Ici (2 : ℝ), ℝ)) × C(Set.Icc (0 : ℝ) 2, ℝ) |
    ∃ u, u.1 ≤ (a : ℝ) ∧ q.2 u + u.1 ^ 2 / 2 ≤ q.1.1 z - 3 * s * Real.sqrt (a : ℝ) / 8}
  have hO : Measurable O := ((ContinuousMap.continuous_restrict _).measurable.comp hH).prodMk
    ((ContinuousMap.continuous_restrict _).measurable.comp hH)
  have hV : Measurable V := (ContinuousMap.continuous_restrict _).measurable.comp hH
  have hA : MeasurableSet A := (measurableSet_le ((ContinuousMap.measurable_eval z).comp measurable_fst) measurable_const).inter
    (measurableSet_le measurable_const (((ContinuousMap.measurable_eval t).comp measurable_snd).add_const 2))
  have hJ : MeasurableSet J := by
    let B := {q : ℝ × C(Set.Icc (0 : ℝ) 2, ℝ) |
      ∃ u, u.1 ≤ (a : ℝ) ∧ q.2 u + u.1 ^ 2 / 2 ≤ q.1 - 3 * s * Real.sqrt (a : ℝ) / 8}
    have hB : MeasurableSet B := measurable_joint_fall _
      (isClosed_le continuous_subtype_val continuous_const) (fun u => u.1 ^ 2 / 2)
      (by fun_prop) (fun x : ℝ => x - 3 * s * Real.sqrt (a : ℝ) / 8) (by fun_prop)
    exact (((ContinuousMap.measurable_eval z).comp measurable_fst.fst).prodMk measurable_snd) hB
  -- The exterior contains both endpoint guards and the literal threshold.
  apply guarded_transfer P O V hO hV A hA J hJ
    (fun ω => (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) (H ω 0) (H ω 2) W : Measure C(Set.Icc (0 : ℝ) 2, ℝ))
      {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
        p u + u.1 ^ 2 / 2 ≤ H ω 0 - 3 * s * Real.sqrt (a : ℝ) / 8}) _ hcomp
  intro ω hω
  exact cgh_free_bridge_forward_full_width_fall_le W hW a ha haSmall s (H ω 0) (H ω 2) hs hω.1 hω.2

/-- CGH `p.locreg`, deterministic reverse conditional comparison and the
accepted `cgh_free_bridge_reverse_full_width_fall_le` imply the guarded fall bound. -/
theorem cgh_guarded_reverse_full_width_fall_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → C(ℝ, ℝ)) (hH : Measurable H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1)
    (s : ℝ) (hs : 32 ≤ s)
    (hcomp :
      letI := interval_standard_borel ((a : ℝ) - 2) (a : ℝ)
      let O := fun ω => ((H ω).restrict (Set.Iic ((a : ℝ) - 2)), (H ω).restrict (Set.Ici (a : ℝ)))
      let V := fun ω => (H ω).restrict (Set.Icc ((a : ℝ) - 2) (a : ℝ))
      ∀ᵐ ω ∂P, condDistrib V O P (O ω)
        {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
          p u + u.1 ^ 2 / 2 ≤ H ω a + (a : ℝ) ^ 2 / 2 - 3 * s * Real.sqrt (a : ℝ) / 8} ≤
        (PathLaws.brownianBridgeLaw (by linarith only : (a : ℝ) - 2 < (a : ℝ))
          (H ω ((a : ℝ) - 2)) (H ω a) W : Measure C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ))
        {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
          p u + u.1 ^ 2 / 2 ≤ H ω a + (a : ℝ) ^ 2 / 2 - 3 * s * Real.sqrt (a : ℝ) / 8}) :
    P {ω | (-s / 4 ≤ H ω ((a : ℝ) - 2) + ((a : ℝ) - 2) ^ 2 / 2 ∧
      H ω a + (a : ℝ) ^ 2 / 2 ≤ s / 4) ∧
      ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
        H ω u.1 + u.1 ^ 2 / 2 ≤ H ω a + (a : ℝ) ^ 2 / 2 - 3 * s * Real.sqrt (a : ℝ) / 8} ≤
      ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 2048)) := by
  let _ : StandardBorelSpace C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ) := interval_standard_borel ((a : ℝ) - 2) (a : ℝ)
  let O := fun ω => ((H ω).restrict (Set.Iic ((a : ℝ) - 2)), (H ω).restrict (Set.Ici (a : ℝ)))
  let V := fun ω => (H ω).restrict (Set.Icc ((a : ℝ) - 2) (a : ℝ))
  let z : Set.Iic ((a : ℝ) - 2) := ⟨(a : ℝ) - 2, le_rfl⟩
  let t : Set.Ici (a : ℝ) := ⟨a, le_rfl⟩
  let A := {x : C(Set.Iic ((a : ℝ) - 2), ℝ) × C(Set.Ici (a : ℝ), ℝ) |
    -s / 4 ≤ x.1 z + ((a : ℝ) - 2) ^ 2 / 2 ∧ x.2 t + (a : ℝ) ^ 2 / 2 ≤ s / 4}
  let J := {q : (C(Set.Iic ((a : ℝ) - 2), ℝ) × C(Set.Ici (a : ℝ), ℝ)) ×
      C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ) |
    ∃ u, 0 ≤ u.1 ∧ q.2 u + u.1 ^ 2 / 2 ≤
      q.1.2 t + (a : ℝ) ^ 2 / 2 - 3 * s * Real.sqrt (a : ℝ) / 8}
  have hO : Measurable O := ((ContinuousMap.continuous_restrict _).measurable.comp hH).prodMk
    ((ContinuousMap.continuous_restrict _).measurable.comp hH)
  have hV : Measurable V := (ContinuousMap.continuous_restrict _).measurable.comp hH
  have hA : MeasurableSet A := (measurableSet_le measurable_const
    (((ContinuousMap.measurable_eval z).comp measurable_fst).add_const _)).inter
    (measurableSet_le (((ContinuousMap.measurable_eval t).comp measurable_snd).add_const _) measurable_const)
  have hJ : MeasurableSet J := by
    let B := {q : ℝ × C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ) |
      ∃ u, 0 ≤ u.1 ∧ q.2 u + u.1 ^ 2 / 2 ≤
        q.1 + (a : ℝ) ^ 2 / 2 - 3 * s * Real.sqrt (a : ℝ) / 8}
    have hB : MeasurableSet B := measurable_joint_fall _
      (isClosed_le continuous_const continuous_subtype_val) (fun u => u.1 ^ 2 / 2)
      (by fun_prop) (fun x : ℝ => x + (a : ℝ) ^ 2 / 2 - 3 * s * Real.sqrt (a : ℝ) / 8) (by fun_prop)
    exact (((ContinuousMap.measurable_eval t).comp measurable_fst.snd).prodMk measurable_snd) hB
  -- The right exterior endpoint supplies the reverse threshold.
  apply guarded_transfer P O V hO hV A hA J hJ
    (fun ω => (PathLaws.brownianBridgeLaw (by linarith only : (a : ℝ) - 2 < (a : ℝ))
      (H ω ((a : ℝ) - 2)) (H ω a) W : Measure C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ))
      {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
        p u + u.1 ^ 2 / 2 ≤ H ω a + (a : ℝ) ^ 2 / 2 - 3 * s * Real.sqrt (a : ℝ) / 8}) _ hcomp
  intro ω hω
  exact cgh_free_bridge_reverse_full_width_fall_le W hW a ha haSmall s (H ω ((a : ℝ) - 2)) (H ω a) hs hω.1 hω.2

end KPZErgodicity
