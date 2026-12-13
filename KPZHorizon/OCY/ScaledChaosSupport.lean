module

public import KPZHorizon.OCY.StripChaos
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledChaosKernel

/-! Support and null-boundary facts for H, WNtrans and prelimit_chaos,
with the endpoint conventions of KH-E45–46. -/

@[expose] public section

open MeasureTheory Filter Set
open PathLaws.Polymer.SemiDiscrete
open scoped ENNReal

namespace KPZHorizon.ScaledChaos

/-- The endpoint levels in H, prelimit_chaos; floors occur only in the level slot. -/
noncomputable def levelInterval (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) : LevelInterval :=
  ⟨(⌊p.1.1 * (N : ℝ)⌋, ⌊p.1.2.2.1 * (N : ℝ)⌋),
    Int.floor_le_floor (mul_le_mul_of_nonneg_right p.2.le (Nat.cast_nonneg N.val))⟩

/-- The ordered horizontal endpoints in H, prelimit_chaos, with KH-E45. -/
noncomputable def orderedEndpoints (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2) : OrderedEndpoints :=
  ⟨(ocyBrownianCoordinate N p.1.1 p.1.2.1,
    ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2), hxy⟩

/-- The initial level in H, prelimit_chaos. -/
theorem levelInterval_fst (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    (levelInterval N p).1.1 = ⌊p.1.1 * (N : ℝ)⌋ := rfl

/-- The terminal level in H, prelimit_chaos. -/
theorem levelInterval_snd (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    (levelInterval N p).1.2 = ⌊p.1.2.2.1 * (N : ℝ)⌋ := rfl

/-- The initial horizontal coordinate in H, prelimit_chaos, with KH-E45. -/
theorem orderedEndpoints_fst (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2) :
    (orderedEndpoints N p hxy).1.1 = ocyBrownianCoordinate N p.1.1 p.1.2.1 := rfl

/-- The terminal horizontal coordinate in H, prelimit_chaos, with KH-E45. -/
theorem orderedEndpoints_snd (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2) :
    (orderedEndpoints N p hxy).1.2 =
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 := rfl

private theorem withEndpoints_map {α β : Type*} (f : α → β) (k : ℕ)
    (a b : α) (z : Fin k → α) (i : Fin (k + 2)) :
    PathLaws.Simplex.withEndpoints k (f a) (f b) (fun j => f (z j)) i =
      f (PathLaws.Simplex.withEndpoints k a b z i) := by
  unfold PathLaws.Simplex.withEndpoints
  refine Fin.cases rfl (fun j => ?_) i
  simp only [Fin.cons_succ]
  refine Fin.lastCases ?_ (fun l => ?_) j
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

/-- Applying the sheared strip map to the endpoint tuple gives the SD level
tuple in H, WNtrans. -/
theorem withEndpoints_level (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) (z : Fin k → ℝ × ℝ)
    (i : Fin (k + 2)) :
    PathLaws.Simplex.withEndpoints k (levelInterval N p).1.1 (levelInterval N p).1.2
      (fun j => ⌊(ocyNoiseShearInv N (z j)).1⌋) i =
      ⌊(PathLaws.Simplex.withEndpoints k (p.1.1, p.1.2.1)
        (p.1.2.2.1, p.1.2.2.2) z i).1 * (N : ℝ)⌋ :=
  by
    simpa only [levelInterval, ocyNoiseShearInv] using
      withEndpoints_map (fun w : ℝ × ℝ => ⌊w.1 * (N : ℝ)⌋) k
        (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z i

/-- Applying the shear to the endpoint tuple gives the SD Brownian-coordinate
tuple in H, WNtrans, including the initial and terminal coordinates. -/
theorem withEndpoints_brownian (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2)
    (z : Fin k → ℝ × ℝ) (i : Fin (k + 2)) :
    PathLaws.Simplex.withEndpoints k (orderedEndpoints N p hxy).1.1
      (orderedEndpoints N p hxy).1.2 (fun j => (ocyNoiseShearInv N (z j)).2) i =
      ocyBrownianCoordinate N
        (PathLaws.Simplex.withEndpoints k (p.1.1, p.1.2.1)
          (p.1.2.2.1, p.1.2.2.2) z i).1
        (PathLaws.Simplex.withEndpoints k (p.1.1, p.1.2.1)
          (p.1.2.2.1, p.1.2.2.2) z i).2 :=
  by
    simpa only [orderedEndpoints, ocyNoiseShearInv] using
      withEndpoints_map (fun w : ℝ × ℝ => ocyBrownianCoordinate N w.1 w.2) k
        (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z i

private theorem shearInv_volume (N : ℕ+) :
    ∃ F : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ),
      (∀ z, F z = ocyNoiseShearInv N z) ∧
      (volume : Measure (ℝ × ℝ)).map F =
        ENNReal.ofReal ((Real.sqrt (N : ℝ) ^ 3)⁻¹) • volume := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.2
  -- WNtrans is a positive dilation followed by a volume-preserving shear.
  obtain ⟨D, hD, hDv⟩ := GreensCDRP.plane_dilation_map_volume (Real.sqrt (N : ℝ))
    (Real.sqrt_pos.mpr hN)
  obtain ⟨H, hH, hHv⟩ := GreensCDRP.plane_shear_map_volume 0 1
  let F := D.trans H
  have hF (z : ℝ × ℝ) : F z = ocyNoiseShearInv N z := by
    rw [show F z = H (D z) from rfl, hH, hD, Real.sq_sqrt hN.le]
    simp only [ocyNoiseShearInv, ocyBrownianCoordinate, sub_zero, one_mul]
    exact Prod.ext (mul_comm _ _) (by ring)
  have hFv : (volume : Measure (ℝ × ℝ)).map F =
      ENNReal.ofReal ((Real.sqrt (N : ℝ) ^ 3)⁻¹) • volume := by
    change (volume : Measure (ℝ × ℝ)).map (H ∘ D) = _
    rw [← Measure.map_map H.measurable D.measurable, hDv, Measure.map_smul, hHv]
    exact H.measurable.aemeasurable
  exact ⟨F, hF, hFv⟩

/-- The inverse Jacobian for the sheared row map in H, WNtrans and
pN2_integral, including the empty product at order zero. -/
theorem shear_strip_map_measure (N : ℕ+) (k : ℕ) :
    (volume : Measure (Fin k → ℝ × ℝ)).map
      (fun z => fun i =>
        (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2)) =
      ENNReal.ofReal ((Real.sqrt (N : ℝ) ^ 3)⁻¹) ^ k •
        (Measure.pi fun _ : Fin k => sdNoiseMeasure) := by
  obtain ⟨F, hF, hFv⟩ := shearInv_volume N
  let c := ENNReal.ofReal ((Real.sqrt (N : ℝ) ^ 3)⁻¹)
  have := F.sigmaFinite_map (μ := (volume : Measure (ℝ × ℝ)))
  have : SigmaFinite (c • (volume : Measure (ℝ × ℝ))) := hFv ▸ this
  have hGm : Measurable (fun z : Fin k → ℝ × ℝ => fun i => F (z i)) := by fun_prop
  have hmap : (volume : Measure (Fin k → ℝ × ℝ)).map (fun z i => F (z i)) =
      c ^ k • volume := by
    change (Measure.pi fun _ : Fin k => (volume : Measure (ℝ × ℝ))).map _ = _
    rw [Measure.pi_map_pi (fun _ => F.measurable.aemeasurable), hFv,
      GreensCDRP.pi_smul_volume_plane]
    rfl
  have heq : (fun z : Fin k → ℝ × ℝ => fun i =>
      (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2)) =
      (fun z : Fin k → ℝ × ℝ => fun i => (⌊(z i).1⌋, (z i).2)) ∘
        (fun z i => F (z i)) := by
    funext z i
    simp only [Function.comp_apply, hF]
  rw [heq, ← Measure.map_map (StripChaos.stripPower_measurePreserving k).measurable hGm,
    hmap, Measure.map_smul, (StripChaos.stripPower_measurePreserving k).map_eq]
  exact (StripChaos.stripPower_measurePreserving k).measurable.aemeasurable

/-- The shear followed by the strip map preserves null sets of row tuples.
This justifies replacing L² representatives in H, WNtrans. -/
theorem shear_strip_quasiMeasurePreserving (N : ℕ+) (k : ℕ) :
    Measure.QuasiMeasurePreserving
      (fun z : Fin k → ℝ × ℝ => fun i =>
        (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2))
      volume (Measure.pi fun _ : Fin k => sdNoiseMeasure) := by
  refine ⟨by unfold ocyNoiseShearInv ocyBrownianCoordinate; fun_prop, ?_⟩
  rw [shear_strip_map_measure]
  exact Measure.smul_absolutelyContinuous

private theorem ae_row_coordinate_ne (u : ℝ) :
    ∀ᵐ w ∂sdNoiseMeasure, w.2 ≠ u := by
  have h : ∀ᵐ v : ℝ ∂volume, v ≠ u := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      (measure_singleton u : volume {u} = 0)
  exact (Measure.quasiMeasurePreserving_snd (μ := (Measure.count : Measure ℤ))
    (ν := volume)).ae h

private theorem ae_row_coordinates_injective (k : ℕ) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure),
      Function.Injective (fun i => (z i).2) := by
  let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
  induction k with
  | zero => exact ae_of_all _ fun _ i => i.elim0
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℤ × ℝ) 0
    have hp : ∀ᵐ p : (ℤ × ℝ) × (Fin k → ℤ × ℝ)
        ∂sdNoiseMeasure.prod (Measure.pi fun _ : Fin k => sdNoiseMeasure),
        Function.Injective (fun i => (e.symm p i).2) := by
      have hm : MeasurableSet {p | Function.Injective (fun i => (e.symm p i).2)} := by
        have he : {p | Function.Injective (fun i => (e.symm p i).2)} =
            ⋂ i : Fin (k + 1), ⋂ j : Fin (k + 1),
              {p | i ≠ j → (e.symm p i).2 ≠ (e.symm p j).2} := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          exact ⟨fun h _ _ hij heq => hij (h heq),
            fun h i j heq => by_contra fun hij => h i j hij heq⟩
        rw [he]
        refine .iInter fun i => .iInter fun j => ?_
        by_cases hij : i = j
        · simp only [hij, ne_eq, not_true_eq_false, false_implies,
            Set.ofPred_true, MeasurableSet.univ]
        · simpa only [hij, ne_eq, not_false_eq_true, true_implies, Set.compl_ofPred,
            Function.comp_apply] using
            (measurableSet_eq_fun
              (measurable_snd.comp ((measurable_pi_apply i).comp e.symm.measurable))
              (measurable_snd.comp ((measurable_pi_apply j).comp e.symm.measurable))).compl
      apply (Measure.ae_prod_iff_ae_ae hm).mpr
      apply ae_of_all
      intro x
      have hne : ∀ᵐ z ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure),
          ∀ j, (z j).2 ≠ x.2 := ae_all_iff.mpr fun j =>
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => sdNoiseMeasure) j).ae
          (ae_row_coordinate_ne x.2)
      filter_upwards [ih, hne] with z hz hzx
      have heq : e.symm (x, z) = Fin.cons x z := by
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.zero_succAbove]
        exact Fin.insertNth_zero' x z
      rw [heq]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => rfl) (fun j' hij => ?_) j
        exact (hzx j' (by simpa only [Fin.cons_zero, Fin.cons_succ] using hij.symm)).elim
      · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
        · exact (hzx i' (by simpa only [Fin.cons_zero, Fin.cons_succ] using hij)).elim
        · exact congrArg Fin.succ (hz (by simpa only [Fin.cons_succ] using hij))
    have h := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) => sdNoiseMeasure) 0).quasiMeasurePreserving.ae hp
    simpa only [e, MeasurableEquiv.symm_apply_apply] using h

private theorem brownian_order_iff (k : ℕ) (x y : ℝ) (hxy : x ≤ y)
    (v : Fin k → ℝ) (hinj : Function.Injective v)
    (hne : ∀ i, v i ≠ x ∧ v i ≠ y) :
    Monotone (PathLaws.Simplex.withEndpoints k x y v) ↔
      StrictMono v ∧ ∀ i, x < v i ∧ v i < y := by
  constructor
  · intro hm
    have hv : Monotone v := by
      intro i j hij
      simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc]
        using hm (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr hij))
    refine ⟨hv.strictMono_of_injective hinj, fun i => ?_⟩
    have hl := hm (Fin.zero_le i.castSucc.succ)
    have hr := hm (Fin.le_last i.castSucc.succ)
    simp only [PathLaws.Simplex.withEndpoints, Fin.cons_zero, Fin.cons_succ,
      Fin.snoc_castSucc, Fin.cons_last, Fin.snoc_last] at hl hr
    exact ⟨lt_of_le_of_ne hl (hne i).1.symm, lt_of_le_of_ne hr (hne i).2⟩
  · rintro ⟨hv, hb⟩
    by_cases hlt : x < y
    · apply StrictMono.monotone
      change StrictMono (Fin.cons x (Fin.snoc v y))
      apply Fin.strictMono_cons.mpr
      constructor
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa only [Fin.snoc_last] using hlt
        · simpa only [Fin.snoc_castSucc] using (hb i).1
      · rw [← Fin.insertNth_last', Fin.strictMono_insertNth_iff]
        exact ⟨hv, fun i _ => (hb i).2,
          fun i hi => (not_le_of_gt i.castSucc_lt_last hi).elim⟩
    · have heq : x = y := le_antisymm hxy (le_of_not_gt hlt)
      have hk : k = 0 := by
        by_contra hk
        have h := hb ⟨0, Nat.pos_of_ne_zero hk⟩
        exact (lt_irrefl x) (h.1.trans (heq ▸ h.2))
      subst k
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      fin_cases i
      exact hxy

/-- The floor ordering and Brownian-coordinate ordering in H, prelimit_chaos,
agree almost everywhere with the SD support. Equality boundaries are null;
order zero and coincident endpoints are included. -/
theorem domain_ae_iff (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2) :
    ∀ᵐ z : Fin k → ℝ × ℝ ∂volume,
      z ∈ scaledChaosDomain k N p ↔
        (fun i => (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2)) ∈
          sdChaosDomain k (levelInterval N p) (orderedEndpoints N p hxy) := by
  let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
  have hne : ∀ᵐ z ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure),
      ∀ i, (z i).2 ≠ (orderedEndpoints N p hxy).1.1 ∧
        (z i).2 ≠ (orderedEndpoints N p hxy).1.2 := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => sdNoiseMeasure) i).ae
      ((ae_row_coordinate_ne _).and (ae_row_coordinate_ne _))
  filter_upwards [(shear_strip_quasiMeasurePreserving N k).ae
    ((ae_row_coordinates_injective k).and hne)] with z hz
  -- Both adjacent weak orderings are monotonicity of the endpoint tuples.
  have hlevel := withEndpoints_level k N p z
  have hbrownian := withEndpoints_brownian k N p hxy z
  change (∀ i : Fin (k + 1), _ ∧ _) ↔ _
  rw [forall_and]
  simp_rw [← hlevel, ← hbrownian]
  rw [← Fin.monotone_iff_le_succ, ← Fin.monotone_iff_le_succ]
  exact and_congr_right fun _ => brownian_order_iff k _ _ hxy _ hz.1 hz.2

/-- The scaled kernel vanishes when the horizontal endpoints are reversed,
as required by H, ZNshort and KH-E45. -/
theorem kernel_eq_zero_of_reversed (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 <
      ocyBrownianCoordinate N p.1.1 p.1.2.1) : scaledChaosKernel k N p = 0 := by
  funext z
  apply Set.indicator_of_notMem
  intro hz
  have hm : Monotone (fun i =>
      ocyBrownianCoordinate N
        (PathLaws.Simplex.withEndpoints k (p.1.1, p.1.2.1)
          (p.1.2.2.1, p.1.2.2.2) z i).1
        (PathLaws.Simplex.withEndpoints k (p.1.1, p.1.2.1)
          (p.1.2.2.1, p.1.2.2.2) z i).2) :=
    Fin.monotone_iff_le_succ.mpr fun i => (hz i).2
  have he := hm (Fin.zero_le (Fin.last (k + 1)))
  simp only [PathLaws.Simplex.withEndpoints, Fin.cons_zero, Fin.cons_last,
    Fin.snoc_last] at he
  exact hxy.not_ge he

end KPZHorizon.ScaledChaos

end
