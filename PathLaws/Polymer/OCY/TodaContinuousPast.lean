module

public import PathLaws.Polymer.OCY.EnsembleAux

@[expose] public section

/-! # Continuous past observations for the O'Connell--Yor ensemble -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PathLaws.Polymer.OCY

/-- The past restriction in O'Connell Proposition 8.1 is continuous. -/
theorem continuous_pastRestriction (N : ℕ) (s : PositiveTime) :
    Continuous (pastRestriction N s) := by
  apply continuous_pi
  intro i
  exact (ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtype_val⟩).comp
    (continuous_apply i)

/-- The whole-state evaluation of `PastPaths` at an observed time is continuous,
as used in O'Connell Proposition 8.1. -/
theorem continuous_past_state_eval (N : ℕ) (s : PositiveTime)
    (u : {u : PositiveTime // u ≤ s}) :
    Continuous (fun p : PastPaths N s => fun i => p i u) := by
  apply continuous_pi
  intro i
  exact (continuous_eval_const u).comp (continuous_apply i)

/-- Whole-state evaluations generate the measurable structure of `PastPaths`
used in O'Connell Proposition 8.1. -/
theorem past_measurableSpace_eq_iSup_state_eval (N : ℕ) (s : PositiveTime) :
    (inferInstance : MeasurableSpace (PastPaths N s)) =
      ⨆ u : {u : PositiveTime // u ≤ s},
        (inferInstance : MeasurableSpace (TodaState N)).comap (fun p i => p i u) := by
  -- The positive half-line is open and its past interval is closed.
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let : LocallyCompactSpace {u : PositiveTime // u ≤ s} := isClosed_Iic.locallyCompactSpace
  -- Expand the two finite-product structures into their scalar evaluations.
  have h : (inferInstance : MeasurableSpace C({u : PositiveTime // u ≤ s}, ℝ)) =
      ⨆ u : {u : PositiveTime // u ≤ s},
        (inferInstance : MeasurableSpace ℝ).comap (fun f : C({u : PositiveTime // u ≤ s}, ℝ) => f u) :=
    ContinuousMap.measurableSpace_eq_iSup_comap_eval
  change (⨆ i : Fin (N + 1), (inferInstance : MeasurableSpace
    C({u : PositiveTime // u ≤ s}, ℝ)).comap (fun p : PastPaths N s => p i)) =
      ⨆ u : {u : PositiveTime // u ≤ s}, (⨆ i : Fin (N + 1),
        (inferInstance : MeasurableSpace ℝ).comap (fun x : TodaState N => x i)).comap
          (fun p : PastPaths N s => fun i => p i u)
  simp_rw [h, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
  exact iSup_comm

/-- Finite intersections of whole-state observation events, including the empty
intersection, for O'Connell Proposition 8.1. -/
def pastCylinders (N : ℕ) (s : PositiveTime) : Set (Set (PastPaths N s)) :=
  piiUnionInter (fun u : {u : PositiveTime // u ≤ s} =>
    {A | MeasurableSet[(inferInstance : MeasurableSpace (TodaState N)).comap
      (fun p : PastPaths N s => fun i => p i u)] A}) univ

/-- The finite observation cylinders of O'Connell Proposition 8.1 form a pi-system. -/
theorem isPiSystem_pastCylinders (N : ℕ) (s : PositiveTime) :
    IsPiSystem (pastCylinders N s) := by
  exact isPiSystem_piiUnionInter _ (fun u => @MeasurableSpace.isPiSystem_measurableSet _
    ((inferInstance : MeasurableSpace (TodaState N)).comap (fun p : PastPaths N s => fun i => p i u))) _

/-- The finite observation cylinders of O'Connell Proposition 8.1 generate
the entire Borel sigma-algebra of the literal continuous past. -/
theorem generateFrom_pastCylinders (N : ℕ) (s : PositiveTime) :
    MeasurableSpace.generateFrom (pastCylinders N s) =
      (inferInstance : MeasurableSpace (PastPaths N s)) := by
  -- Finite intersections generate the supremum of the observation fields.
  let m : {u : PositiveTime // u ≤ s} → MeasurableSpace (PastPaths N s) :=
    fun u => (inferInstance : MeasurableSpace (TodaState N)).comap (fun p i => p i u)
  change MeasurableSpace.generateFrom (piiUnionInter (fun u => {A | MeasurableSet[m u] A}) univ) = _
  rw [generateFrom_piiUnionInter_measurableSet m]
  simpa only [iSup_pos, mem_univ] using (past_measurableSpace_eq_iSup_state_eval N s).symm

/-- The state evaluations of `PastPaths` are measurable in O'Connell Proposition 8.1. -/
theorem measurable_past_state_eval (N : ℕ) (s : PositiveTime)
    (u : {u : PositiveTime // u ≤ s}) :
    Measurable (fun p : PastPaths N s => fun i => p i u) := by
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let : LocallyCompactSpace {u : PositiveTime // u ≤ s} := isClosed_Iic.locallyCompactSpace
  exact (continuous_past_state_eval N s u).measurable

/-- The literal `pastRestriction` is measurable for O'Connell Proposition 8.1. -/
theorem measurable_pastRestriction (N : ℕ) (s : PositiveTime) :
    Measurable (pastRestriction N s) := by
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let : LocallyCompactSpace {u : PositiveTime // u ≤ s} := isClosed_Iic.locallyCompactSpace
  exact (continuous_pastRestriction N s).measurable

/-- The empty observation cylinder belongs to the cylinder family in O'Connell
Proposition 8.1. -/
theorem univ_mem_pastCylinders (N : ℕ) (s : PositiveTime) :
    univ ∈ pastCylinders N s := by
  classical
  refine ⟨∅, by simp, fun _ => univ, by simp, ?_⟩
  simp

/-- Finite-cylinder identities determine the joint law of the entire continuous
past and the future state in O'Connell Proposition 8.1. -/
theorem past_future_joint_of_cylinders {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (s : PositiveTime)
    (t : ℝ≥0) (T : Ω → EnsemblePaths N) (hT : Measurable T)
    (K : Kernel (TodaState N) (TodaState N)) [IsMarkovKernel K]
    (h : ∀ A ∈ pastCylinders N s, ∀ B : Set (TodaState N), MeasurableSet B →
      P ((fun ω => (pastRestriction N s (T ω),
        ensemblePoint N (T ω) ⟨s.1 + t, add_pos_of_pos_of_nonneg s.2 t.2⟩)) ⁻¹' (A ×ˢ B)) =
      ∫⁻ p in A, K (fun i => p i ⟨s, le_rfl⟩) B ∂(P.map (fun ω => pastRestriction N s (T ω)))) :
    P.map (fun ω => (pastRestriction N s (T ω),
      ensemblePoint N (T ω) ⟨s.1 + t, add_pos_of_pos_of_nonneg s.2 t.2⟩)) =
      (P.map (fun ω => pastRestriction N s (T ω))) ⊗ₘ
        K.comap (fun p : PastPaths N s => fun i => p i ⟨s, le_rfl⟩)
          (measurable_past_state_eval N s ⟨s, le_rfl⟩) := by
  classical
  -- The two coordinates of the joint map are measurable.
  let X : Ω → PastPaths N s := fun ω => pastRestriction N s (T ω)
  let Y : Ω → TodaState N := fun ω =>
    ensemblePoint N (T ω) ⟨s.1 + t, add_pos_of_pos_of_nonneg s.2 t.2⟩
  have hX : Measurable X := (measurable_pastRestriction N s).comp hT
  have hY : Measurable Y := by
    apply measurable_pi_iff.mpr
    intro i
    exact (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp hT)
  -- Rectangles with a past cylinder and a measurable future set form a generating pi-system.
  let C : Set (Set (PastPaths N s)) := pastCylinders N s
  let D : Set (Set (TodaState N)) := {B | @MeasurableSet _ (inferInstance : MeasurableSpace (TodaState N)) B}
  have hspan : IsCountablySpanning C := ⟨fun _ => univ, fun _ => univ_mem_pastCylinders N s, iUnion_const _⟩
  have hgen : MeasurableSpace.generateFrom (image2 (· ×ˢ ·) C D) = (inferInstance : MeasurableSpace (PastPaths N s × TodaState N)) :=
    generateFrom_eq_prod (generateFrom_pastCylinders N s)
      MeasurableSpace.generateFrom_measurableSet hspan isCountablySpanning_measurableSet
  have hpi : IsPiSystem (image2 (· ×ˢ ·) C D) :=
    (isPiSystem_pastCylinders N s).prod MeasurableSpace.isPiSystem_measurableSet
  have huniv : (univ : Set (PastPaths N s × TodaState N)) ∈ image2 (· ×ˢ ·) C D := by
    exact ⟨univ, univ_mem_pastCylinders N s, univ, (show univ ∈ D from @MeasurableSet.univ _ (inferInstance : MeasurableSpace (TodaState N))), univ_prod_univ⟩
  -- Finite-measure uniqueness extends the assumed rectangle identities.
  apply Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ) hgen.symm hpi
    (iUnion_const _) (fun _ => huniv) (fun _ => measure_ne_top _ _)
  rintro _ ⟨A, hA, B, hB, rfl⟩
  have hmA : MeasurableSet A := by
    have hh := MeasurableSpace.measurableSet_generateFrom (show A ∈ pastCylinders N s from hA)
    rw [generateFrom_pastCylinders N s] at hh
    exact hh
  have hmB : MeasurableSet B := hB
  rw [Measure.map_apply (hX.prodMk hY) (hmA.prod hmB), Measure.compProd_apply_prod hmA hmB]
  exact h A hA B hmB

/-- The right endpoint of `pastRestriction` is the current `ensemblePoint`,
as used in O'Connell Theorem 3.1(1). -/
theorem pastRestriction_endpoint (N : ℕ) (s : PositiveTime) (η : EnsemblePaths N) :
    (fun i => pastRestriction N s η i ⟨s, le_rfl⟩) = ensemblePoint N η s := by
  rfl

/-- Finite-cylinder identities imply the evaluated conditional law of the future
given the entire continuous past in O'Connell Theorem 3.1. -/
theorem past_future_condDistrib_of_cylinders {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (s : PositiveTime)
    (t : ℝ≥0) (T : Ω → EnsemblePaths N) (hT : Measurable T)
    (K : Kernel (TodaState N) (TodaState N)) [IsMarkovKernel K]
    (h : ∀ A ∈ pastCylinders N s, ∀ B : Set (TodaState N), MeasurableSet B →
      P ((fun ω => (pastRestriction N s (T ω),
        ensemblePoint N (T ω) ⟨s.1 + t, add_pos_of_pos_of_nonneg s.2 t.2⟩)) ⁻¹' (A ×ˢ B)) =
      ∫⁻ p in A, K (fun i => p i ⟨s, le_rfl⟩) B ∂(P.map (fun ω => pastRestriction N s (T ω)))) :
    ∀ᵐ ω ∂P,
      condDistrib
        (fun v => ensemblePoint N (T v) ⟨s.1 + t, add_pos_of_pos_of_nonneg s.2 t.2⟩)
        (fun v => pastRestriction N s (T v)) P (pastRestriction N s (T ω)) =
        K (ensemblePoint N (T ω) s) := by
  -- Both the full past and the future state are measurable.
  have hX : Measurable (fun ω => pastRestriction N s (T ω)) :=
    (measurable_pastRestriction N s).comp hT
  have hY : Measurable (fun ω =>
      ensemblePoint N (T ω) ⟨s.1 + t, add_pos_of_pos_of_nonneg s.2 t.2⟩) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp hT)
  -- The joint law identifies the conditional kernel; pull it back along the past.
  have hjoint := past_future_joint_of_cylinders P N s t T hT K h
  have hae := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hY hjoint
  have hback := ae_of_ae_map hX.aemeasurable hae
  filter_upwards [hback] with ω hω
  simpa only [Kernel.comap_apply, pastRestriction_endpoint] using hω

end PathLaws.Polymer.OCY

end
