module

public import KPZHorizon.OCY.FixedOrderKernel
public import KPZHorizon.OCY.PoissonProduct
public import KPZHorizon.OCY.ChaosVariance
public import Mathlib.Algebra.BigOperators.Fin

/-! The finite level/gap sum and the mass transport in H `856`–`prelimitint`. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators

namespace KPZHorizon.FixedOrder

private def firstGaps (k : ℕ) (m : ℤ) (v : Fin k → ℤ) : Fin k → ℤ :=
  fun i => Fin.cons (α := fun _ => ℤ) m v i.succ - Fin.cons (α := fun _ => ℤ) m v i.castSucc

private def fromGaps (k : ℕ) (m : ℤ) (g : Fin k → ℤ) : Fin k → ℤ :=
  fun i => m + Fin.partialSum g i.succ

private theorem partial_sum_last (k : ℕ) (g : Fin k → ℤ) :
    Fin.partialSum g (Fin.last k) = ∑ i, g i := by
  simp [Fin.partialSum, List.sum_take_ofFn]

private theorem reconstruct (k : ℕ) (m : ℤ) (v : Fin k → ℤ) (j : Fin (k + 1)) :
    m + Fin.partialSum (firstGaps k m v) j = Fin.cons (α := fun _ => ℤ) m v j := by
  induction j using Fin.induction with
  | zero => simp only [Fin.partialSum_zero, add_zero, Fin.cons_zero]
  | succ i ih =>
    rw [Fin.partialSum_succ]
    dsimp only [firstGaps]
    linarith only [ih]

private theorem from_endpoints (k : ℕ) (m : ℤ) (g : Fin k → ℤ) (j : Fin (k + 1)) :
    Fin.cons (α := fun _ => ℤ) m (fromGaps k m g) j = m + Fin.partialSum g j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero, Fin.partialSum_zero, add_zero]
  · rfl

private def gapTuples (k : ℕ) (d : ℤ) : Set (Fin k → ℤ) :=
  {g | (∀ i, 0 ≤ g i) ∧ ∑ i, g i ≤ d}

private theorem levels_iff_gaps (k : ℕ) (m n : ℤ) (v : Fin k → ℤ) :
    v ∈ levelSimplex k m n ↔ firstGaps k m v ∈ gapTuples k (n - m) := by
  have he : PathLaws.Simplex.withEndpoints k m n v =
      Fin.snoc (Fin.cons (α := fun _ => ℤ) m v) n :=
    Fin.cons_snoc_eq_snoc_cons m v n
  change Monotone (PathLaws.Simplex.withEndpoints k m n v) ↔ _
  rw [Fin.monotone_iff_le_succ]
  constructor
  · intro hv
    refine ⟨fun i => ?_, ?_⟩
    · have hh := hv i.castSucc
      rw [he, Fin.succ_castSucc] at hh
      simpa only [Fin.snoc_castSucc, firstGaps, sub_nonneg] using hh
    · have hh := hv (Fin.last k)
      rw [he, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc] at hh
      have hr := reconstruct k m v (Fin.last k)
      rw [partial_sum_last] at hr
      linarith only [hh, hr]
  · rintro ⟨hg, hs⟩ i
    rw [he]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      have hr := reconstruct k m v (Fin.last k)
      rw [partial_sum_last] at hr
      linarith only [hs, hr]
    · rw [Fin.succ_castSucc]
      simp only [Fin.snoc_castSucc]
      exact sub_nonneg.mp (hg j)

private noncomputable def levelGapEquiv (k : ℕ) (m n : ℤ) :
    levelSimplex k m n ≃ gapTuples k (n - m) where
  toFun v := ⟨firstGaps k m v.val, (levels_iff_gaps k m n v.val).mp v.property⟩
  invFun g := ⟨fromGaps k m g.val, (levels_iff_gaps k m n _).mpr (by
    have he : firstGaps k m (fromGaps k m g.val) = g.val := by
      funext i
      rw [firstGaps, from_endpoints, from_endpoints, Fin.partialSum_succ]
      ring
    rw [he]
    exact g.property)⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    exact reconstruct k m v.val i.succ
  right_inv g := by
    apply Subtype.ext
    funext i
    change firstGaps k m (fromGaps k m g.val) i = g.val i
    rw [firstGaps, from_endpoints, from_endpoints, Fin.partialSum_succ]
    ring

private noncomputable def gapDensity (k : ℕ) (d : ℤ) (g : Fin k → ℤ) : ℝ :=
  (gapTuples k d).indicator (fun g => (∏ i, 1 / Real.sqrt (max (g i) 1 : ℤ)) *
    (1 / Real.sqrt (max (d - ∑ i, g i) 1 : ℤ))) g

private theorem gap_weight (k : ℕ) (m n : ℤ) (v : levelSimplex k m n) :
    (∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k m n v i) 1 : ℕ)) =
      gapDensity k (n - m) (firstGaps k m v.val) := by
  have he : PathLaws.Simplex.withEndpoints k m n v.val =
      Fin.snoc (Fin.cons (α := fun _ => ℤ) m v.val) n :=
    Fin.cons_snoc_eq_snoc_cons m v.val n
  have hgap (i : Fin (k + 1)) : (levelGap k m n v i : ℤ) =
      Fin.snoc (α := fun _ => ℤ) (firstGaps k m v.val) (n - m - ∑ j, firstGaps k m v.val j) i := by
    rw [levelGap, Int.toNat_of_nonneg (sub_nonneg.mpr (v.property i.castSucc_le_succ)), he]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      have hr := reconstruct k m v.val (Fin.last k)
      rw [partial_sum_last] at hr
      linarith only [hr]
    · rw [Fin.succ_castSucc]
      simp only [Fin.snoc_castSucc, firstGaps]
  have hmax (i : Fin (k + 1)) : ((max (levelGap k m n v i) 1 : ℕ) : ℝ) =
      ((max (Fin.snoc (α := fun _ => ℤ) (firstGaps k m v.val)
        (n - m - ∑ j, firstGaps k m v.val j) i) 1 : ℤ) : ℝ) := by
    exact_mod_cast congrArg (fun r : ℤ => max r 1) (hgap i)
  rw [gapDensity, Set.indicator_of_mem ((levels_iff_gaps k m n _).mp v.property)]
  simp_rw [hmax]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem gap_density_mass (k : ℕ) (m n : ℤ) (hmn : m ≤ n) :
    Integrable (gapDensity k (n - m)) (Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ))) ∧
    (∫ g, gapDensity k (n - m) g ∂Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ))) =
      ∑' v : levelSimplex k m n,
        ∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k m n v i) 1 : ℕ) := by
  classical
  let : Fintype (levelSimplex k m n) := (ChaosBound.finite_levels k ⟨(m, n), hmn⟩).fintype
  let : Fintype (gapTuples k (n - m)) := Fintype.ofEquiv _ (levelGapEquiv k m n)
  have hfin : (gapTuples k (n - m)).Finite := Set.toFinite _
  have hsupport : Function.support (fun g => ‖gapDensity k (n - m) g‖) ⊆ gapTuples k (n - m) := by
    intro g hg
    by_contra hn
    have hz : gapDensity k (n - m) g = 0 := Set.indicator_of_notMem hn _
    apply hg
    change ‖gapDensity k (n - m) g‖ = 0
    rw [hz, norm_zero]
  have hcount : Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ)) = Measure.count := by
    apply ext_of_measurableAtoms
    intro g
    simp only [measurableAtom_of_measurableSingletonClass, Measure.pi_singleton,
      Measure.count_singleton, Finset.prod_const_one]
  have hi : Integrable (gapDensity k (n - m))
      (Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ))) := by
    rw [hcount, integrable_count_iff]
    exact summable_of_hasFiniteSupport (hfin.subset hsupport)
  refine ⟨hi, ?_⟩
  have hs := integral_countable hi
  simp only [Measure.real, Measure.pi_singleton, Measure.count_singleton,
    Finset.prod_const_one, ENNReal.toReal_one, one_smul] at hs
  have hsupp : Function.support (gapDensity k (n - m)) ⊆ gapTuples k (n - m) := by
    intro g hg
    by_contra hn
    exact hg (Set.indicator_of_notMem hn _)
  rw [hs, ← tsum_subtype_eq_of_support_subset hsupp]
  rw [← (levelGapEquiv k m n).tsum_eq]
  apply tsum_congr
  intro v
  exact (gap_weight k m n v).symm

private theorem grid_density_ae (k : ℕ) (N : ℕ+) (d : ℤ) :
    PathLaws.FlooredSimplex.flooredDensity k N d =ᵐ[volume]
      fun v => Real.sqrt (N : ℝ) ^ (k + 1) * gapDensity k d (fun i => ⌊(N : ℝ) * v i⌋) := by
  classical
  have hne : ∀ᵐ v : Fin k → ℝ ∂volume, ∀ i, v i ≠ 0 :=
    ae_all_iff.mpr (fun i => Measure.ae_eval_ne (fun _ : Fin k => (volume : Measure ℝ)) i 0)
  filter_upwards [hne] with v hv
  let g : Fin k → ℤ := fun i => ⌊(N : ℝ) * v i⌋
  have hpos : (∀ i, 0 < v i) ↔ ∀ i, 0 ≤ g i := by
    constructor
    · intro h i; exact Int.floor_nonneg.mpr (mul_nonneg (by positivity) (h i).le)
    · intro h i
      have hz : 0 ≤ (N : ℝ) * v i := Int.floor_nonneg.mp (h i)
      have hv0 : 0 ≤ v i := nonneg_of_mul_nonneg_right hz (by positivity : (0 : ℝ) < N)
      exact lt_of_le_of_ne hv0 (hv i).symm
  have hdom : v ∈ PathLaws.FlooredSimplex.flooredSimplex k N d ↔ g ∈ gapTuples k d :=
    and_congr hpos Iff.rfl
  by_cases hd : g ∈ gapTuples k d
  · rw [PathLaws.FlooredSimplex.flooredDensity, dite_eq_left (hdom.mpr hd),
      gapDensity, Set.indicator_of_mem hd]
    dsimp only [PathLaws.FlooredSimplex.flooredWeight]
    simp_rw [Real.sqrt_div (show (0 : ℝ) ≤ N by positivity)]
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, one_mul, pow_succ]
    dsimp only [g]
    ring
  · rw [PathLaws.FlooredSimplex.flooredDensity, dite_eq_right (mt hdom.mp hd),
      gapDensity, Set.indicator_of_notMem hd, mul_zero]

/-- H `prelimitint`: the grid mass is the finite weak-level gap-weight sum,
with N^((1-k)/2) supplied by the cell volumes and square-root factors. -/
theorem grid_mass_eq_level_sum (k : ℕ) (N : ℕ+) (s t : ℝ) (hst : s < t) :
    Integrable (gridDensity k N s t) volume ∧
    (∫ v, gridDensity k N s t v) =
      Real.sqrt (N : ℝ) ^ (k + 1) * ((N : ℝ)⁻¹) ^ k *
        ∑' v : levelSimplex k ⌊(N : ℝ) * s⌋ ⌊(N : ℝ) * t⌋,
          ∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k ⌊(N : ℝ) * s⌋ ⌊(N : ℝ) * t⌋ v i) 1 : ℕ) := by
  have hmn := Int.floor_mono (mul_le_mul_of_nonneg_left hst.le (show (0 : ℝ) ≤ N by positivity))
  obtain ⟨hi, hm⟩ := gap_density_mass k ⌊(N : ℝ) * s⌋ ⌊(N : ℝ) * t⌋ hmn
  obtain ⟨hsi, hs⟩ := scaled_floor_integral k N _ hi
  refine ⟨((hsi.const_mul _).congr (grid_density_ae k N _).symm), ?_⟩
  dsimp only [gridDensity, gridLevelGap]
  rw [integral_congr_ae (grid_density_ae k N _), integral_const_mul, hs, hm]
  ring

private theorem measurable_simplex (k : ℕ) (x y : ℝ) :
    MeasurableSet (PathLaws.Simplex.orderedSimplex k x y) := by
  have hc (i : Fin (k + 2)) : Measurable (fun v : Fin k → ℝ =>
      PathLaws.Simplex.withEndpoints k x y v i) := by
    unfold PathLaws.Simplex.withEndpoints
    refine Fin.cases measurable_const (fun j => ?_) i
    simp only [Fin.cons_succ]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Fin.snoc_last] using (measurable_const : Measurable (fun _ : Fin k → ℝ => y))
    · simpa only [Fin.snoc_castSucc] using (measurable_pi_apply j : Measurable (fun v : Fin k → ℝ => v j))
  change MeasurableSet {v | ∀ i j, i < j → _ < _}
  simp only [Set.ofPred_forall]
  exact .iInter (fun i => .iInter (fun j => .iInter (fun _ => measurableSet_lt (hc i) (hc j))))

private noncomputable def rowSection (k : ℕ) (m n : ℤ) (x y : ℝ)
    (v : levelSimplex k m n) (w : Fin k → ℝ) : ℝ := by
  classical
  exact if h : w ∈ PathLaws.Simplex.orderedSimplex k x y then
    poissonG k m n x y v ⟨w, h⟩ else 0

private theorem row_section_mass (k : ℕ) (m n : ℤ) (hmn : m ≤ n) (x y : ℝ) (hxy : x < y)
    (v : levelSimplex k m n) : Integrable (rowSection k m n x y v) volume ∧
    (∫ w, rowSection k m n x y v w) =
      ∫ w, poissonG k m n x y v w ∂PathLaws.Simplex.simplexMeasure k x y := by
  have hs := measurable_simplex k x y
  have hi := (poisson_g_monomial_integral k n m hmn y x hxy v).1
  have he : (fun w : PathLaws.Simplex.orderedSimplex k x y => rowSection k m n x y v w.val) =
      poissonG k m n x y v := by
    funext w; exact dite_eq_left w.property
  have hOn : IntegrableOn (rowSection k m n x y v) (PathLaws.Simplex.orderedSimplex k x y) := by
    apply (integrableOn_iff_comap_subtypeVal hs).mpr
    change Integrable (fun w : PathLaws.Simplex.orderedSimplex k x y => rowSection k m n x y v w.val) _
    rw [he]
    exact hi
  have hsupp : Function.support (rowSection k m n x y v) ⊆ PathLaws.Simplex.orderedSimplex k x y := by
    intro w hw
    by_contra hn
    exact hw (dite_eq_right hn)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).mp hOn, ?_⟩
  have hext : (PathLaws.Simplex.orderedSimplex k x y).indicator (rowSection k m n x y v) =
      rowSection k m n x y v := by
    funext w
    by_cases hw : w ∈ PathLaws.Simplex.orderedSimplex k x y
    · exact Set.indicator_of_mem hw _
    · rw [Set.indicator_of_notMem hw]
      unfold rowSection
      rw [dite_eq_right hw]
  have hv : (∫ w, rowSection k m n x y v w) =
      ∫ w in PathLaws.Simplex.orderedSimplex k x y, rowSection k m n x y v w := by
    rw [← integral_indicator hs, hext]
  rw [hv, ← integral_subtype_comap hs]
  change (∫ w : PathLaws.Simplex.orderedSimplex k x y, rowSection k m n x y v w.val ∂_) = _
  rw [he]
  rfl

private noncomputable def rowMajorant (k : ℕ) (m n : ℤ) (x y : ℝ)
    (z : Fin k → ℤ × ℝ) : ℝ :=
  ∑' v : levelSimplex k m n,
    ({v.val} : Set (Fin k → ℤ)).indicator (fun _ => (1 : ℝ)) (fun i => (z i).1) *
      rowSection k m n x y v (fun i => (z i).2)

private theorem row_majorant_apply (k : ℕ) (m n : ℤ) (x y : ℝ) (z : Fin k → ℤ × ℝ) :
    rowMajorant k m n x y z = (by
      classical
      exact if h : (fun i => (z i).1) ∈ levelSimplex k m n then
        rowSection k m n x y ⟨_, h⟩ (fun i => (z i).2) else 0) := by
  classical
  by_cases h : (fun i => (z i).1) ∈ levelSimplex k m n
  · rw [dite_eq_left h, rowMajorant, tsum_eq_single (⟨_, h⟩ : levelSimplex k m n)]
    · rw [Set.indicator_of_mem (Set.mem_singleton _), one_mul]
    · intro v hv
      rw [Set.indicator_of_notMem (show (fun i => (z i).1) ∉ ({v.val} : Set (Fin k → ℤ)) from
        fun he => hv (Subtype.ext he.symm)), zero_mul]
  · rw [dite_eq_right h, rowMajorant]
    refine (tsum_congr ?_).trans tsum_zero
    intro v
    rw [Set.indicator_of_notMem (show (fun i => (z i).1) ∉ ({v.val} : Set (Fin k → ℤ)) from
      fun he => h (he ▸ v.property)), zero_mul]

private theorem endpoint_map {α β : Type*} (f : α → β) (k : ℕ) (a b : α) (z : Fin k → α) :
    f ∘ PathLaws.Simplex.withEndpoints k a b z =
      PathLaws.Simplex.withEndpoints k (f a) (f b) (fun i => f (z i)) := by
  simp only [PathLaws.Simplex.withEndpoints, Fin.comp_cons, Fin.comp_snoc]
  rfl

private theorem ae_spatial_ties (k : ℕ) (x y : ℝ) (hxy : x < y) :
    ∀ᵐ z : Fin k → ℝ × ℝ ∂volume, ∀ i : Fin (k + 1),
      PathLaws.Simplex.withEndpoints k x y (fun j => (z j).2) i.castSucc ≠
        PathLaws.Simplex.withEndpoints k x y (fun j => (z j).2) i.succ := by
  have hp : MeasurePreserving (fun z : Fin k → ℝ × ℝ => fun i => Prod.swap (z i)) volume volume :=
    measurePreserving_pi _ _ (fun _ => Measure.measurePreserving_swap)
  have hh := hp.quasiMeasurePreserving.ae
    (ae_adjacent_time_ne k (⟨(x, 0, y, 0), hxy⟩ : ↥GreensCDRP.strictTimeOrderedQuadruples))
  filter_upwards [hh] with z hz i
  have he := endpoint_map Prod.fst k (x, (0 : ℝ)) (y, 0) (fun j => Prod.swap (z j))
  change (fun j => (PathLaws.Simplex.withEndpoints k (x, (0 : ℝ)) (y, 0)
    (fun j => Prod.swap (z j)) j).1) = PathLaws.Simplex.withEndpoints k x y (fun j => (z j).2) at he
  rw [← congrFun he i.castSucc, ← congrFun he i.succ]
  exact hz i

private theorem majorant_row_identity (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) (z : Fin k → ℝ × ℝ)
    (htie : ∀ i : Fin (k + 1),
      PathLaws.Simplex.withEndpoints k (ocyBrownianCoordinate N p.1.1 p.1.2.1)
        (ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2)
        (fun j => ocyBrownianCoordinate N (z j).1 (z j).2) i.castSucc ≠
      PathLaws.Simplex.withEndpoints k (ocyBrownianCoordinate N p.1.1 p.1.2.1)
        (ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2)
        (fun j => ocyBrownianCoordinate N (z j).1 (z j).2) i.succ) :
    scaledChaosMajorant k N p z = (N : ℝ) ^ (k + 1) *
      rowMajorant k ⌊p.1.1 * (N : ℝ)⌋ ⌊p.1.2.2.1 * (N : ℝ)⌋
        (ocyBrownianCoordinate N p.1.1 p.1.2.1) (ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2)
        (fun j => (⌊(z j).1 * (N : ℝ)⌋, ocyBrownianCoordinate N (z j).1 (z j).2)) := by
  classical
  let q := PathLaws.Simplex.withEndpoints k (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z
  have hf := endpoint_map (fun r : ℝ × ℝ => ⌊r.1 * (N : ℝ)⌋) k
    (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z
  have hu := endpoint_map (fun r : ℝ × ℝ => ocyBrownianCoordinate N r.1 r.2) k
    (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z
  have hlev : (fun j => ⌊(z j).1 * (N : ℝ)⌋) ∈
      levelSimplex k ⌊p.1.1 * (N : ℝ)⌋ ⌊p.1.2.2.1 * (N : ℝ)⌋ ↔
      ∀ i : Fin (k + 1), ⌊(q i.castSucc).1 * (N : ℝ)⌋ ≤ ⌊(q i.succ).1 * (N : ℝ)⌋ := by
    change Monotone _ ↔ _
    rw [Fin.monotone_iff_le_succ, ← hf]
    rfl
  have hspa : (fun j => ocyBrownianCoordinate N (z j).1 (z j).2) ∈
      PathLaws.Simplex.orderedSimplex k (ocyBrownianCoordinate N p.1.1 p.1.2.1)
        (ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2) ↔
      ∀ i : Fin (k + 1), ocyBrownianCoordinate N (q i.castSucc).1 (q i.castSucc).2 ≤
        ocyBrownianCoordinate N (q i.succ).1 (q i.succ).2 := by
    change StrictMono _ ↔ _
    rw [Fin.strictMono_iff_lt_succ]
    apply forall_congr'
    intro i
    have hn := htie i
    rw [← congrFun hu i.castSucc, ← congrFun hu i.succ] at hn
    rw [← congrFun hu i.castSucc, ← congrFun hu i.succ]
    exact lt_iff_le_and_ne.trans (and_iff_left hn)
  have hd : z ∈ scaledChaosDomain k N p ↔
      ((fun j => ⌊(z j).1 * (N : ℝ)⌋) ∈ levelSimplex k ⌊p.1.1 * (N : ℝ)⌋ ⌊p.1.2.2.1 * (N : ℝ)⌋ ∧
      (fun j => ocyBrownianCoordinate N (z j).1 (z j).2) ∈
        PathLaws.Simplex.orderedSimplex k (ocyBrownianCoordinate N p.1.1 p.1.2.1)
          (ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2)) := by
    rw [hlev, hspa]
    exact forall_and
  rw [row_majorant_apply]
  by_cases hl : (fun j => ⌊(z j).1 * (N : ℝ)⌋) ∈
      levelSimplex k ⌊p.1.1 * (N : ℝ)⌋ ⌊p.1.2.2.1 * (N : ℝ)⌋
  · rw [dite_eq_left hl, rowSection]
    split_ifs with hs
    · rw [scaledChaosMajorant, Set.indicator_of_mem (hd.mpr ⟨hl, hs⟩)]
      have hpi : Real.sqrt Real.pi ^ (k + 1) = Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
        congr 1; ring
      simp only [poissonG, levelGap, PathLaws.Simplex.gap]
      simp_rw [← congrFun hf, ← congrFun hu]
      simp only [Function.comp_apply]
      rw [hpi]
      ring
    · rw [scaledChaosMajorant, Set.indicator_of_notMem (fun h => hs (hd.mp h).2), mul_zero]
  · rw [dite_eq_right hl, scaledChaosMajorant,
      Set.indicator_of_notMem (fun h => hl (hd.mp h).1), mul_zero]

private theorem row_majorant_mass (k : ℕ) (m n : ℤ) (hmn : m ≤ n) (x y : ℝ) (hxy : x < y) :
    Integrable (rowMajorant k m n x y)
      (Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ).prod volume)) ∧
    (∫ z, rowMajorant k m n x y z
      ∂Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ).prod volume)) =
      Real.exp (-2 * (y - x)) * (2 : ℝ) ^ (2 * (n - m).toNat) *
        (y - x) ^ (2 * (n - m).toNat + k) /
          (Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) * ((2 * (n - m).toNat + k).factorial : ℝ)) *
        ∑' v : levelSimplex k m n,
          ∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k m n v i) 1 : ℕ) := by
  classical
  let : Fintype (levelSimplex k m n) := (ChaosBound.finite_levels k ⟨(m, n), hmn⟩).fintype
  let μ := Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ))
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℤ ℝ (Fin k)
  have hp := measurePreserving_arrowProdEquivProdArrow ℤ ℝ (Fin k)
    (fun _ => Measure.count) (fun _ => volume)
  let f (v : levelSimplex k m n) := ({v.val} : Set (Fin k → ℤ)).indicator (fun _ => (1 : ℝ))
  have hfi (v) : Integrable (f v) μ :=
    (integrable_indicator_iff (measurableSet_singleton _)).mpr
      (integrableOn_const (by simp [μ, Measure.pi_singleton]))
  have hfv (v) : (∫ a, f v a ∂μ) = 1 := by
    rw [show f v = ({v.val} : Set (Fin k → ℤ)).indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator (measurableSet_singleton _), integral_const]
    simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      μ, Measure.pi_singleton, Measure.count_singleton, Finset.prod_const_one,
      ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hterm (v) := (hfi v).mul_prod (row_section_mass k m n hmn x y hxy v).1
  have hsplit : Integrable (fun p : (Fin k → ℤ) × (Fin k → ℝ) =>
      ∑ v : levelSimplex k m n, f v p.1 * rowSection k m n x y v p.2) (μ.prod volume) :=
    integrable_finsetSum _ (fun v _ => hterm v)
  have hsplit_eq : (fun p : (Fin k → ℤ) × (Fin k → ℝ) => rowMajorant k m n x y (e.symm p)) =
      fun p => ∑ v : levelSimplex k m n, f v p.1 * rowSection k m n x y v p.2 := by
    funext p; simp only [rowMajorant, tsum_fintype]; rfl
  have hint : Integrable (rowMajorant k m n x y)
      (Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ).prod volume)) := by
    apply (hp.symm.integrable_comp_emb e.symm.measurableEmbedding).mp
    change Integrable (fun p => rowMajorant k m n x y (e.symm p)) (μ.prod volume)
    rw [hsplit_eq]
    exact hsplit
  refine ⟨hint, ?_⟩
  rw [← hp.symm.integral_comp' (rowMajorant k m n x y)]
  change (∫ p, rowMajorant k m n x y (e.symm p) ∂μ.prod volume) = _
  rw [hsplit_eq, integral_finsetSum _ (fun v _ => hterm v)]
  simp_rw [integral_prod_mul, hfv, one_mul, (row_section_mass k m n hmn x y hxy _).2,
    (poisson_g_monomial_integral k n m hmn y x hxy _).2]
  rw [tsum_fintype, Finset.mul_sum]

private theorem shear_powers (k : ℕ) (r : ℝ) (hr : 0 < r) :
    (r ^ 2) ^ (k + 1) * ((r ^ 3)⁻¹) ^ k = r * r ^ (k + 1) * ((r ^ 2)⁻¹) ^ k := by
  have h₂ : (r ^ 2) ^ k = (r ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have h₃ : (r ^ 3) ^ k = (r ^ k) ^ 3 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [pow_succ (r ^ 2) k, pow_succ r k, inv_pow, inv_pow, h₂, h₃]
  field_simp

/-- H `856`, `eq:Dir_int`, and `prelimitint`, KH-E49: reversing the shear,
integrating the spatial monomials, and summing the weak level cells gives
exactly the grid mass with its fixed-order prefactor. -/
theorem majorant_integral_eq_grid (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hL : ocyBrownianCoordinate N p.1.1 p.1.2.1 <
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2) :
    Integrable (scaledChaosMajorant k N p) volume ∧ Integrable (gridDensity k N p.1.1 p.1.2.2.1) volume ∧
    (let d := (⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋).toNat
     let L := ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 - ocyBrownianCoordinate N p.1.1 p.1.2.1
     (∫ z, scaledChaosMajorant k N p z) = Real.sqrt ((max d 1 : ℕ) / (N : ℝ)) *
       centralBinomialCorrection d * (∏ i : Fin k, L / (2 * (d : ℝ) + i.val + 1)) *
         pN N p.1.2.2.1 p.1.2.2.2 p.1.1 p.1.2.1 ^ 2 / Real.sqrt Real.pi ^ k *
           ∫ v, gridDensity k N p.1.1 p.1.2.2.1 v) := by
  let m := ⌊p.1.1 * (N : ℝ)⌋
  let n := ⌊p.1.2.2.1 * (N : ℝ)⌋
  let U := ocyBrownianCoordinate N p.1.1 p.1.2.1
  let V := ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2
  let d := (n - m).toNat
  let L := V - U
  have hmn : m ≤ n := Int.floor_mono (mul_le_mul_of_nonneg_right p.property.le (by positivity))
  obtain ⟨hi, hrow⟩ := row_majorant_mass k m n hmn U V hL
  obtain ⟨hfi, hfloor⟩ := floor_integral k _ hi
  obtain ⟨_, hshear⟩ := shear_integral k N _ hfi
  obtain ⟨hgi, hgrid⟩ := grid_mass_eq_level_sum k N p.1.1 p.1.2.2.1 p.property
  rw [mul_comm (N : ℝ) p.1.1, mul_comm (N : ℝ) p.1.2.2.1] at hgrid
  refine ⟨majorant_integrable k N p, hgi, ?_⟩
  -- Spatial-order ties are null before and after the invertible shear.
  have hae := shear_ae k N _ (ae_spatial_ties k U V hL)
  have he : scaledChaosMajorant k N p =ᵐ[volume] fun z => (N : ℝ) ^ (k + 1) *
      rowMajorant k m n U V (fun j => (⌊(N : ℝ) * (z j).1⌋,
        ocyBrownianCoordinate N (z j).1 (z j).2)) := by
    filter_upwards [hae] with z hz
    simpa only [mul_comm] using majorant_row_identity k N p z hz
  have hmass := integral_congr_ae he
  rw [integral_const_mul, hshear, hfloor, hrow] at hmass
  have hpi : Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) = Real.sqrt Real.pi ^ (k + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have hpow := shear_powers k (Real.sqrt (N : ℝ)) (by positivity)
  rw [Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)] at hpow
  change (∫ z, scaledChaosMajorant k N p z) = _
  rw [mass_prefactor_factorial, hgrid, hmass, hpi]
  have hgap : (p.1.2.2.1 - p.1.1) * (N : ℝ) + Real.sqrt (N : ℝ) * (p.1.2.2.2 - p.1.2.1) = L := by
    dsimp only [L, U, V, ocyBrownianCoordinate]; ring
  rw [pN, hgap, PathLaws.Poisson.q_formula _ _ (sub_nonneg.mpr hmn) (sub_pos.mpr hL).le]
  have hexp : Real.exp (-L) ^ 2 = Real.exp (-2 * L) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp only [mul_pow, div_pow, ← pow_mul]
  rw [hexp, Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)]
  rw [← mul_assoc, hpow]
  rw [pow_add]
  dsimp only [m, n, U, V, L, d]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)]

/-- H `856`–`prelimitint`, KH-E49: the nonnegative comparison kernels are
integrable, converge almost everywhere, and have convergent total mass. -/
theorem scaled_chaos_majorant_integral_tendsto_impl (k : ℕ)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    (∀ N : ℕ+, Integrable (scaledChaosMajorant k N p) volume) ∧
    Integrable (fun z => GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2) volume ∧
    (∀ᵐ z ∂(volume : Measure (Fin k → ℝ × ℝ)),
      Tendsto (fun N : ℕ+ => scaledChaosMajorant k N p z) atTop
        (𝓝 (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2))) ∧
    Tendsto (fun N : ℕ+ => ∫ z, scaledChaosMajorant k N p z) atTop
      (𝓝 (∫ z, GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2)) := by
  cases k with
  | zero => exact majorant_zero_order p
  | succ k =>
    refine ⟨fun N => majorant_integrable (k + 1) N p, rho_sq_integrable (k + 1) p,
      majorant_tendsto_ae (k + 1) p, ?_⟩
    -- The grid mass limit and the scalar normalization have the heat-convolution mass as product.
    have h := (mass_prefactor_tendsto (k + 1) p).mul
      (grid_integral_tendsto_impl (k + 1) (Nat.succ_pos k) p.1.1 p.1.2.2.1 p.property).2.2
    rw [← (rho_sq_integral_eq_grid (k + 1) p).2.2] at h
    apply h.congr'
    filter_upwards [(scaling_gaps p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.property).1] with N hN
    exact (majorant_integral_eq_grid (k + 1) N p (sub_pos.mp hN.2)).2.2.symm

/-- H `L2diffWN`: generalized dominated convergence upgrades the deterministic
kernel limit to L², retaining integrability at every finite scale. -/
theorem scaled_chaos_kernel_l2_tendsto_impl (k : ℕ)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    (∀ N : ℕ+, MemLp (scaledChaosKernel k N p) 2 volume) ∧
    MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume ∧
    (∀ N : ℕ+, Integrable (fun z => (scaledChaosKernel k N p z -
      GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2) volume) ∧
    Tendsto (fun N : ℕ+ => ∫ z, (scaledChaosKernel k N p z -
      GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2) atTop (𝓝 0) := by
  by_cases hk : k = 0
  · subst k; exact kernel_l2_zero_order p
  refine ⟨fun N => kernel_memLp k N p, rho_memLp k p, fun N => difference_sq_integrable k N p, ?_⟩
  obtain ⟨hM, hr, hMa, hMi⟩ := scaled_chaos_majorant_integral_tendsto_impl k p
  obtain ⟨C, hC, hb⟩ := difference_sq_bound k
  let R := GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
  -- Use the varying comparison density and its fixed squared-heat-kernel limit.
  apply integral_tendsto_zero_of_varying_bound volume
    (fun N z => (scaledChaosKernel k N p z - R z) ^ 2)
    (fun N z => C * (scaledChaosMajorant k N p z + R z ^ 2))
    (fun z => C * (R z ^ 2 + R z ^ 2))
    (fun N => difference_sq_integrable k N p) (fun N => ((hM N).add hr).const_mul C)
    ((hr.add hr).const_mul C) (fun _ _ => sq_nonneg _) (fun z => by positivity)
    (fun N z => hb N p z) (difference_sq_tendsto_ae k p)
  · filter_upwards [hMa] with z hz
    exact (hz.add_const (R z ^ 2)).const_mul C
  · have h := (hMi.add_const (∫ z, R z ^ 2)).const_mul C
    have hrR : Integrable (fun z => R z ^ 2) volume := hr
    have hAdd (N : ℕ+) : (∫ z, scaledChaosMajorant k N p z + R z ^ 2) =
        (∫ z, scaledChaosMajorant k N p z) + ∫ z, R z ^ 2 := by
      simpa only [Pi.add_apply] using integral_add (hM N) hrR
    have hRR : (∫ z, R z ^ 2 + R z ^ 2) = (∫ z, R z ^ 2) + ∫ z, R z ^ 2 := by
      simpa only [Pi.add_apply] using integral_add hrR hrR
    simp_rw [integral_const_mul, hAdd]
    rw [hRR]
    exact h

end KPZHorizon.FixedOrder

end
