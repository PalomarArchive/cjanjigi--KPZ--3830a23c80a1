module

public import KPZHorizon.OCY.ChaosVariance
public import KPZHorizon.Frozen.OCY.PoissonProduct.LevelGap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.BigOperators.Intervals

/-! Floor-cell integration and the half-power Dirichlet mass in H `eq:Dirnm`. -/

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete
open scoped BigOperators ENNReal

namespace KPZHorizon.ChaosBound

/-- H `eq:Dir_int`: the linear change from ordered positions to successive gaps. -/
private noncomputable def firstGapMap : (k : ℕ) → (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)
  | 0 => LinearMap.id
  | k + 1 =>
    { toFun := fun v => Fin.cons (v 0) (fun i => v i.succ - v i.castSucc)
      map_add' := by
        intro v w
        ext i
        refine Fin.cases rfl (fun j => ?_) i
        simp only [Fin.cons_succ, Pi.add_apply]
        ring
      map_smul' := by
        intro a v
        ext i
        refine Fin.cases rfl (fun j => ?_) i
        simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

private theorem first_gap_apply (k : ℕ) (v : Fin k → ℝ) (i : Fin k) :
    firstGapMap k v i = Fin.cons (α := fun _ => ℝ) 0 v i.succ - Fin.cons (α := fun _ => ℝ) 0 v i.castSucc := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [firstGapMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero,
        Fin.cons_succ, Fin.castSucc_zero, sub_zero]
    · simp only [firstGapMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ,
        ← Fin.succ_castSucc, Fin.cons_succ]

private theorem first_gap_sum (k : ℕ) (v : Fin k → ℝ) :
    ∑ i, firstGapMap k v i = Fin.cons (α := fun _ => ℝ) 0 v (Fin.last k) := by
  simp_rw [first_gap_apply]
  have h₁ := Fin.sum_univ_succ (Fin.cons (0 : ℝ) v)
  have h₂ := Fin.sum_univ_castSucc (Fin.cons (0 : ℝ) v)
  simp only [Fin.cons_zero] at h₁
  rw [Finset.sum_sub_distrib]
  linear_combination h₂ - h₁

private theorem first_gap_det (k : ℕ) : (LinearMap.toMatrix' (firstGapMap k)).det = 1 := by
  classical
  cases k with
  | zero => simp only [Matrix.det_isEmpty]
  | succ k =>
    have htri : (LinearMap.toMatrix' (firstGapMap (k + 1))).IsLowerTriangular := by
      intro i
      change ∀ j : Fin (k + 1), i < j → _
      refine Fin.cases ?_ (fun a => ?_) i
      · intro j hij
        rw [LinearMap.toMatrix'_apply]
        have hj : (0 : Fin (k + 1)) ≠ j := ne_of_lt hij
        simp only [firstGapMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero]
        exact Pi.single_eq_of_ne hj 1
      · intro j hij
        rw [LinearMap.toMatrix'_apply]
        have hj₁ : a.succ ≠ j := ne_of_lt hij
        have hj₂ : a.castSucc ≠ j := ne_of_lt (a.castSucc_lt_succ.trans hij)
        simp only [firstGapMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ,
          Pi.single_eq_of_ne hj₁, Pi.single_eq_of_ne hj₂, sub_self]
    rw [Matrix.det_of_isLowerTriangular _ htri]
    have hdiag (i : Fin (k + 1)) : LinearMap.toMatrix' (firstGapMap (k + 1)) i i = 1 := by
      rw [LinearMap.toMatrix'_apply]
      refine Fin.cases ?_ (fun a => ?_) i
      · simp only [firstGapMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Pi.single_eq_same]
      · simp only [firstGapMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ,
          Pi.single_eq_same, Pi.single_eq_of_ne (ne_of_lt a.castSucc_lt_succ), sub_zero]
    simp_rw [hdiag]
    exact Finset.prod_const_one

private theorem first_gap_preserving (k : ℕ) :
    MeasurePreserving (firstGapMap k) volume volume ∧ MeasurableEmbedding (firstGapMap k) := by
  classical
  let M := LinearMap.toMatrix' (firstGapMap k)
  -- The gap matrix is lower triangular with every diagonal entry equal to one.
  have hdet : M.det = 1 := first_gap_det k
  let e := (Matrix.toLinearEquiv' M (Matrix.invertibleOfIsUnitDet M
    (by rw [hdet]; exact isUnit_one))).toContinuousLinearEquiv
  have he : (e : (Fin k → ℝ) → (Fin k → ℝ)) = firstGapMap k := by
    funext v
    change Matrix.toLin' (LinearMap.toMatrix' (firstGapMap k)) v = firstGapMap k v
    rw [Matrix.toLin'_toMatrix']
  have hm : Measure.map (firstGapMap k) volume = volume := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := M) (by rw [hdet]; norm_num)
    simpa only [M, Matrix.toLin'_toMatrix', hdet, inv_one, abs_one,
      ENNReal.ofReal_one, one_smul] using h
  exact ⟨⟨he ▸ e.continuous.measurable, hm⟩, he ▸ e.toHomeomorph.measurableEmbedding⟩

private def gapSimplex (k : ℕ) (L : ℝ) : Set (Fin k → ℝ) :=
  {t | (∀ i, 0 < t i) ∧ ∑ i, t i < L}

private theorem gap_coordinates (k : ℕ) (L : ℝ) (v : Fin k → ℝ) :
    (∀ i : Fin k,
      PathLaws.Simplex.withEndpoints k 0 L v i.castSucc.succ -
        PathLaws.Simplex.withEndpoints k 0 L v i.castSucc.castSucc = firstGapMap k v i) ∧
    (PathLaws.Simplex.withEndpoints k 0 L v (Fin.last k).succ -
      PathLaws.Simplex.withEndpoints k 0 L v (Fin.last k).castSucc =
        L - ∑ i, firstGapMap k v i) := by
  have he : PathLaws.Simplex.withEndpoints k 0 L v =
      Fin.snoc (Fin.cons (α := fun _ => ℝ) 0 v) L := Fin.cons_snoc_eq_snoc_cons 0 v L
  constructor
  · intro i
    rw [he, Fin.succ_castSucc]
    simp only [Fin.snoc_castSucc, first_gap_apply]
  · rw [he, first_gap_sum]
    simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]

private theorem ordered_iff_gap (k : ℕ) (L : ℝ) (v : Fin k → ℝ) :
    v ∈ PathLaws.Simplex.orderedSimplex k 0 L ↔ firstGapMap k v ∈ gapSimplex k L := by
  change StrictMono (PathLaws.Simplex.withEndpoints k 0 L v) ↔ _
  rw [Fin.strictMono_iff_lt_succ, Fin.forall_iff_castSucc]
  constructor
  · rintro ⟨hl, hi⟩
    constructor
    · intro i
      have h := sub_pos.mpr (hi i)
      rw [(gap_coordinates k L v).1] at h
      exact h
    · have h := sub_pos.mpr hl
      rw [(gap_coordinates k L v).2, sub_pos] at h
      exact h
  · intro ht
    constructor
    · rw [← sub_pos, (gap_coordinates k L v).2, sub_pos]
      exact ht.2
    · intro i
      rw [← sub_pos, (gap_coordinates k L v).1]
      exact ht.1 i

private theorem gap_dirichlet_mass (k : ℕ) (L : ℝ) (hL : 0 < L) :
    IntegrableOn (fun t : Fin k → ℝ =>
      (∏ i, (t i) ^ (-(1 / 2 : ℝ))) * (L - ∑ i, t i) ^ (-(1 / 2 : ℝ)))
      (gapSimplex k L) ∧
    (∫ t in gapSimplex k L,
      (∏ i, (t i) ^ (-(1 / 2 : ℝ))) * (L - ∑ i, t i) ^ (-(1 / 2 : ℝ))) =
      L ^ (((k : ℝ) - 1) / 2) * Real.sqrt Real.pi ^ (k + 1) /
        Real.Gamma (((k : ℝ) + 1) / 2) := by
  let S := gapSimplex k L
  let G : (Fin k → ℝ) → ℝ := S.indicator (fun t =>
    (∏ i, (t i) ^ (-(1 / 2 : ℝ))) * (L - ∑ i, t i) ^ (-(1 / 2 : ℝ)))
  let F : (Fin k → ℝ) → ℝ := (PathLaws.Simplex.orderedSimplex k 0 L).indicator
    (fun v => ∏ i : Fin (k + 1),
      (PathLaws.Simplex.withEndpoints k 0 L v i.succ -
        PathLaws.Simplex.withEndpoints k 0 L v i.castSucc) ^ (-(1 / 2 : ℝ)))
  have hS : MeasurableSet S := by
    change MeasurableSet {t : Fin k → ℝ | (∀ i, 0 < t i) ∧ ∑ i, t i < L}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (by fun_prop) measurable_const)
  obtain ⟨hmp, hemb⟩ := first_gap_preserving k
  have hO : MeasurableSet (PathLaws.Simplex.orderedSimplex k 0 L) := by
    have he : PathLaws.Simplex.orderedSimplex k 0 L = firstGapMap k ⁻¹' S := by
      ext v
      exact ordered_iff_gap k L v
    rw [he]
    exact hS.preimage hmp.measurable
  -- The volume-preserving gap coordinates transport the existing Dirichlet integral.
  have hFG : G ∘ firstGapMap k = F := by
    funext v
    by_cases hv : v ∈ PathLaws.Simplex.orderedSimplex k 0 L
    · dsimp only [Function.comp_def, G, F]
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem ((ordered_iff_gap k L v).mp hv)]
      rw [Fin.prod_univ_castSucc]
      simp_rw [(gap_coordinates k L v).1, (gap_coordinates k L v).2]
    · dsimp only [Function.comp_def, G, F]
      rw [Set.indicator_of_notMem hv,
        Set.indicator_of_notMem (mt (ordered_iff_gap k L v).mpr hv)]
  obtain ⟨hi, hv⟩ := PathLaws.Simplex.dirichlet_integral_impl k 0 L hL
    (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num)
  have hF : Integrable F := by
    apply (integrable_indicator_iff hO).mpr
    have h := (integrableOn_iff_comap_subtypeVal hO (μ := volume)
      (f := fun v : Fin k → ℝ => ∏ i : Fin (k + 1),
        (PathLaws.Simplex.withEndpoints k 0 L v i.succ -
          PathLaws.Simplex.withEndpoints k 0 L v i.castSucc) ^ (-(1 / 2 : ℝ)))).mpr
    apply h
    have he : PathLaws.Simplex.dirichletWeight k 0 L (fun _ => (1 / 2 : ℝ)) =
        fun v => ∏ i : Fin (k + 1),
          (PathLaws.Simplex.withEndpoints k 0 L v.val i.succ -
            PathLaws.Simplex.withEndpoints k 0 L v.val i.castSucc) ^ (-(1 / 2 : ℝ)) := by
      funext v
      simp only [PathLaws.Simplex.dirichletWeight, PathLaws.Simplex.gap,
        show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
    rw [he] at hi
    exact hi
  refine ⟨(integrable_indicator_iff hS).mp ((hmp.integrable_comp_emb hemb).mp (hFG ▸ hF)), ?_⟩
  calc
    _ = ∫ t, G t := (integral_indicator hS).symm
    _ = ∫ v, F v := by rw [← hmp.integral_comp hemb G]; rw [← hFG]; rfl
    _ = ∫ v : PathLaws.Simplex.orderedSimplex k 0 L,
        PathLaws.Simplex.dirichletWeight k 0 L (fun _ => (1 / 2 : ℝ)) v
        ∂PathLaws.Simplex.simplexMeasure k 0 L := by
      rw [show (∫ v, F v) = ∫ v in PathLaws.Simplex.orderedSimplex k 0 L,
        ∏ i : Fin (k + 1),
          (PathLaws.Simplex.withEndpoints k 0 L v i.succ -
            PathLaws.Simplex.withEndpoints k 0 L v i.castSucc) ^ (-(1 / 2 : ℝ)) from integral_indicator hO]
      dsimp only [PathLaws.Simplex.simplexMeasure, PathLaws.Simplex.dirichletWeight, PathLaws.Simplex.gap]
      norm_num only [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
      exact (integral_subtype_comap hO _).symm
    _ = _ := by
      rw [hv]
      simp only [sub_zero, Finset.sum_const, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        Real.Gamma_one_half_eq, mul_one_div]
      congr 3
      ring

private theorem level_gap_real (k : ℕ) (mn : PathLaws.Polymer.SemiDiscrete.LevelInterval)
    (nv : levelSimplex k mn.1.1 mn.1.2) (i : Fin (k + 1)) :
    (levelGap k mn.1.1 mn.1.2 nv i : ℝ) =
      ((PathLaws.Simplex.withEndpoints k mn.1.1 mn.1.2 nv.val i.succ -
        PathLaws.Simplex.withEndpoints k mn.1.1 mn.1.2 nv.val i.castSucc : ℤ) : ℝ) := by
  have h := Int.toNat_of_nonneg (sub_nonneg.mpr (nv.property i.castSucc_le_succ))
  exact_mod_cast h

private theorem sum_level_gaps (k : ℕ) (mn : PathLaws.Polymer.SemiDiscrete.LevelInterval)
    (nv : levelSimplex k mn.1.1 mn.1.2) :
    ∑ i : Fin (k + 1), (levelGap k mn.1.1 mn.1.2 nv i : ℝ) =
      (mn.1.2 - mn.1.1 : ℤ) := by
  simp_rw [level_gap_real, Int.cast_sub]
  let f : Fin (k + 2) → ℝ := fun i =>
    ((PathLaws.Simplex.withEndpoints k mn.1.1 mn.1.2 nv.val i : ℤ) : ℝ)
  have h₁ := Fin.sum_univ_succ f
  have h₂ := Fin.sum_univ_castSucc f
  have ht : ∑ i : Fin (k + 1), (f i.succ - f i.castSucc) = f (Fin.last (k + 1)) - f 0 := by
    rw [Finset.sum_sub_distrib]
    linear_combination h₂ - h₁
  simpa only [f, PathLaws.Simplex.withEndpoints, Fin.cons_last, Fin.snoc_last,
    Fin.cons_zero, Int.cast_sub] using ht

private theorem level_first_gap (k : ℕ) (mn : PathLaws.Polymer.SemiDiscrete.LevelInterval)
    (nv : levelSimplex k mn.1.1 mn.1.2) (i : Fin k) :
    (levelGap k mn.1.1 mn.1.2 nv i.castSucc : ℝ) =
      firstGapMap k (fun j => (nv.val j : ℝ) - mn.1.1) i := by
  rw [level_gap_real]
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.cons_zero,
        Fin.snoc_apply_zero, firstGapMap, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sub,
        Fin.castSucc_zero]
    · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, ← Fin.succ_castSucc,
        Fin.snoc_castSucc, firstGapMap, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sub]
      simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
      ring

private theorem first_level_gaps_injective (k : ℕ) (mn : PathLaws.Polymer.SemiDiscrete.LevelInterval)
    (v w : levelSimplex k mn.1.1 mn.1.2)
    (h : ∀ i : Fin k, levelGap k mn.1.1 mn.1.2 v i.castSucc =
      levelGap k mn.1.1 mn.1.2 w i.castSucc) : v = w := by
  have he : firstGapMap k (fun i => (v.val i : ℝ) - mn.1.1) =
      firstGapMap k (fun i => (w.val i : ℝ) - mn.1.1) := by
    ext i
    rw [← level_first_gap, ← level_first_gap, h i]
  have hc := (first_gap_preserving k).2.injective he
  apply Subtype.ext
  funext i
  have hi := congrFun hc i
  have hi' : (v.val i : ℝ) = w.val i := by linarith only [hi]
  exact_mod_cast hi'

private def levelCell (k : ℕ) (mn : PathLaws.Polymer.SemiDiscrete.LevelInterval)
    (nv : levelSimplex k mn.1.1 mn.1.2) : Set (Fin k → ℝ) :=
  Set.univ.pi (fun i => Set.Ioo (levelGap k mn.1.1 mn.1.2 nv i.castSucc : ℝ)
    ((levelGap k mn.1.1 mn.1.2 nv i.castSucc : ℝ) + 1))

private theorem cell_measurable (k : ℕ) (mn : PathLaws.Polymer.SemiDiscrete.LevelInterval)
    (nv : levelSimplex k mn.1.1 mn.1.2) : MeasurableSet (levelCell k mn nv) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

private theorem cell_volume (k : ℕ) (mn : PathLaws.Polymer.SemiDiscrete.LevelInterval)
    (nv : levelSimplex k mn.1.1 mn.1.2) : volume (levelCell k mn nv) = 1 := by
  simp only [levelCell, volume_pi, Measure.pi_pi, Real.volume_Ioo, add_sub_cancel_left,
    ENNReal.ofReal_one, Finset.prod_const_one]

private theorem cells_disjoint (k : ℕ) (mn : PathLaws.Polymer.SemiDiscrete.LevelInterval) :
    Pairwise (fun v w : levelSimplex k mn.1.1 mn.1.2 =>
      Disjoint (levelCell k mn v) (levelCell k mn w)) := by
  intro v w hne
  apply Set.disjoint_left.mpr
  intro t hv hw
  apply hne
  apply first_level_gaps_injective k mn v w
  intro i
  have hvf : ⌊t i⌋ = (levelGap k mn.1.1 mn.1.2 v i.castSucc : ℤ) := by
    apply Int.floor_eq_iff.mpr
    exact ⟨(hv i (Set.mem_univ i)).1.le, (hv i (Set.mem_univ i)).2⟩
  have hwf : ⌊t i⌋ = (levelGap k mn.1.1 mn.1.2 w i.castSucc : ℤ) := by
    apply Int.floor_eq_iff.mpr
    exact ⟨(hw i (Set.mem_univ i)).1.le, (hw i (Set.mem_univ i)).2⟩
  exact_mod_cast hvf.symm.trans hwf

private theorem cell_subset (k : ℕ) (hk : 1 ≤ k)
    (mn : PathLaws.Polymer.SemiDiscrete.LevelInterval)
    (nv : levelSimplex k mn.1.1 mn.1.2) :
    levelCell k mn nv ⊆ gapSimplex k ((mn.1.2 - mn.1.1 : ℤ) + k) := by
  intro t ht
  have hb (i : Fin k) := ht i (Set.mem_univ i)
  constructor
  · intro i
    exact lt_of_le_of_lt (Nat.cast_nonneg _) (hb i).1
  · have hs := Finset.sum_lt_sum (fun i (_ : i ∈ Finset.univ) => (hb i).2.le)
      ⟨⟨0, hk⟩, Finset.mem_univ _, (hb ⟨0, hk⟩).2⟩
    have hsum := sum_level_gaps k mn nv
    rw [Fin.sum_univ_castSucc] at hsum
    have hlast : 0 ≤ (levelGap k mn.1.1 mn.1.2 nv (Fin.last k) : ℝ) := Nat.cast_nonneg _
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
    linarith only [hs, hsum, hlast]

private theorem inv_sqrt_bound (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hab : a ≤ c * b) :
    1 / Real.sqrt b ≤ Real.sqrt c * a ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hb) (Real.sqrt_pos.mpr ha)).mpr
  rw [one_mul, ← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt hab

private theorem cell_weight_bound (k : ℕ) (hk : 1 ≤ k)
    (mn : PathLaws.Polymer.SemiDiscrete.LevelInterval)
    (nv : levelSimplex k mn.1.1 mn.1.2) (t : Fin k → ℝ) (ht : t ∈ levelCell k mn nv) :
    (∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k mn.1.1 mn.1.2 nv i) 1 : ℕ)) ≤
      (Real.sqrt 2 ^ k * Real.sqrt (k + 1 : ℕ)) *
        ((∏ i, (t i) ^ (-(1 / 2 : ℝ))) *
          (((mn.1.2 - mn.1.1 : ℤ) : ℝ) + k - ∑ i, t i) ^ (-(1 / 2 : ℝ))) := by
  let a := levelGap k mn.1.1 mn.1.2 nv
  let L : ℝ := ((mn.1.2 - mn.1.1 : ℤ) : ℝ) + k
  have htS := cell_subset k hk mn nv ht
  have hmax (i : Fin (k + 1)) : (0 : ℝ) < (max (a i) 1 : ℕ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right (a i) 1))
  -- On each floor cell, each integer denominator controls its real coordinate.
  have hf (i : Fin k) : 1 / Real.sqrt (max (a i.castSucc) 1 : ℕ) ≤
      Real.sqrt 2 * (t i) ^ (-(1 / 2 : ℝ)) := by
    apply inv_sqrt_bound _ _ _ (htS.1 i) (hmax _) (by norm_num)
    have hti := (ht i (Set.mem_univ i)).2
    have ha : (a i.castSucc : ℝ) ≤ (max (a i.castSucc) 1 : ℕ) := by exact_mod_cast le_max_left (a i.castSucc) 1
    have h1 : (1 : ℝ) ≤ (max (a i.castSucc) 1 : ℕ) := by exact_mod_cast le_max_right (a i.castSucc) 1
    linarith only [hti, ha, h1]
  -- The remaining gap uses the sum of all the first gaps, as in KH-E40.
  have hlast : 1 / Real.sqrt (max (a (Fin.last k)) 1 : ℕ) ≤
      Real.sqrt (k + 1 : ℕ) * (L - ∑ i, t i) ^ (-(1 / 2 : ℝ)) := by
    apply inv_sqrt_bound _ _ _ (sub_pos.mpr htS.2) (hmax _) (by positivity)
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (ht i (Set.mem_univ i)).1.le)
    have hsum := sum_level_gaps k mn nv
    rw [Fin.sum_univ_castSucc] at hsum
    have ha : (a (Fin.last k) : ℝ) ≤ (max (a (Fin.last k)) 1 : ℕ) := by exact_mod_cast le_max_left (a (Fin.last k)) 1
    have h1 : (1 : ℝ) ≤ (max (a (Fin.last k)) 1 : ℕ) := by exact_mod_cast le_max_right (a (Fin.last k)) 1
    have hmul := mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr h1)
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith only [hs, hsum, ha, hmul]
  have hp := Finset.prod_le_prod₀
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
      one_div_nonneg.mpr (Real.sqrt_nonneg (max (a i.castSucc) 1 : ℕ)))
    (fun i _ => hf i)
  rw [Fin.prod_univ_castSucc]
  calc
    _ ≤ (∏ i : Fin k, Real.sqrt 2 * (t i) ^ (-(1 / 2 : ℝ))) *
        (Real.sqrt (k + 1 : ℕ) * (L - ∑ i, t i) ^ (-(1 / 2 : ℝ))) := by
      apply mul_le_mul hp hlast (one_div_nonneg.mpr (Real.sqrt_nonneg _))
      apply Finset.prod_nonneg
      intro i _
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (htS.1 i).le _)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring

/-- H `eq:Dirnm` through `sin3`, KH-E40: integrate the disjoint unit floor cells
and dominate their inverse square-root weights by the Dirichlet density. -/
theorem level_composition_mass (k : ℕ) (hk : 1 ≤ k)
    (mn : PathLaws.Polymer.SemiDiscrete.LevelInterval) :
    (∑' nv : levelSimplex k mn.1.1 mn.1.2,
      ∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k mn.1.1 mn.1.2 nv i) 1 : ℕ)) ≤
      (Real.sqrt 2 ^ k * Real.sqrt (k + 1 : ℕ)) *
        (((mn.1.2 - mn.1.1 : ℤ) : ℝ) + k) ^ (((k : ℝ) - 1) / 2) *
        Real.sqrt Real.pi ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2) := by
  classical
  let : Fintype (levelSimplex k mn.1.1 mn.1.2) := (finite_levels k mn).fintype
  let L : ℝ := ((mn.1.2 - mn.1.1 : ℤ) : ℝ) + k
  let S := gapSimplex k L
  let H : (Fin k → ℝ) → ℝ := fun t =>
    (∏ i, (t i) ^ (-(1 / 2 : ℝ))) * (L - ∑ i, t i) ^ (-(1 / 2 : ℝ))
  let G := S.indicator H
  let C : ℝ := Real.sqrt 2 ^ k * Real.sqrt (k + 1 : ℕ)
  have hL : 0 < L := by
    have hd : (0 : ℝ) ≤ (mn.1.2 - mn.1.1 : ℤ) := by exact_mod_cast sub_nonneg.mpr mn.property
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    exact add_pos_of_nonneg_of_pos hd hk'
  have hS : MeasurableSet S := by
    change MeasurableSet {t : Fin k → ℝ | (∀ i, 0 < t i) ∧ ∑ i, t i < L}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (by fun_prop) measurable_const)
  obtain ⟨hH, hmass⟩ := gap_dirichlet_mass k L hL
  have hG : Integrable G := (integrable_indicator_iff hS).mpr hH
  have hG0 (t : Fin k → ℝ) : 0 ≤ G t := by
    by_cases ht : t ∈ S
    · rw [show G t = H t from Set.indicator_of_mem ht H]
      exact mul_nonneg (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (ht.1 i).le _))
        (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
    · rw [show G t = 0 from Set.indicator_of_notMem ht H]
  -- Each cell has volume one, so integrating its constant weight recovers the sum.
  have hcell (nv : levelSimplex k mn.1.1 mn.1.2) :
      (∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k mn.1.1 mn.1.2 nv i) 1 : ℕ)) ≤
        C * ∫ t in levelCell k mn nv, G t := by
    have hfinite : IsFiniteMeasure (volume.restrict (levelCell k mn nv)) :=
      isFiniteMeasure_restrict.mpr (by rw [cell_volume]; exact ENNReal.one_ne_top)
    rw [← integral_const_mul]
    calc
      _ = ∫ _t in levelCell k mn nv,
          ∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k mn.1.1 mn.1.2 nv i) 1 : ℕ) := by
        rw [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter, cell_volume, ENNReal.toReal_one, one_smul]
      _ ≤ _ := by
        apply integral_mono_ae (integrable_const _) (hG.integrableOn.const_mul C)
        filter_upwards [ae_restrict_mem (cell_measurable k mn nv)] with t ht
        rw [show G t = H t from Set.indicator_of_mem (cell_subset k hk mn nv ht) H]
        exact cell_weight_bound k hk mn nv t ht
  -- Disjoint cells lie in the enlarged gap simplex; integrate the Dirichlet majorant.
  rw [tsum_fintype]
  calc
    _ ≤ ∑ nv : levelSimplex k mn.1.1 mn.1.2, C * ∫ t in levelCell k mn nv, G t :=
      Finset.sum_le_sum (fun nv _ => hcell nv)
    _ = C * ∫ t in ⋃ nv : levelSimplex k mn.1.1 mn.1.2, levelCell k mn nv, G t := by
      rw [← Finset.mul_sum, integral_iUnion_fintype (cell_measurable k mn)
        (cells_disjoint k mn) (fun _ => hG.integrableOn)]
    _ ≤ C * ∫ t, G t := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hG (Filter.Eventually.of_forall hG0)) (by positivity)
    _ = _ := by
      rw [show (∫ t, G t) = ∫ t in S, H t from integral_indicator hS, hmass]
      ring

end KPZHorizon.ChaosBound

end
