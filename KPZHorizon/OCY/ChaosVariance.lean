module

public import KPZHorizon.Frozen.OCY.Chaos.SdChaosKernel
public import KPZHorizon.Frozen.OCY.Chaos.SdNoiseMeasure
public import GaussianAnalysis.Frozen.KH.MultipleIntegralOrderedNorm.IsOrderedKernel
public import KPZHorizon.Frozen.OCY.PoissonProduct.PoissonSqProduct
public import PathLaws.Integration.DirichletSimplex
public import PathLaws.Poisson.SquaredProduct
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Deterministic kernel identities in H `OCYchaos`, with the endpoint conventions
of KH-E39. -/

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete
open scoped ENNReal

namespace KPZHorizon
namespace ChaosBound

private theorem measurable_q : Measurable (fun p : ℤ × ℝ => PathLaws.Poisson.q p.1 p.2) := by
  apply measurable_from_prod_countable_right
  intro n
  by_cases hn : 0 ≤ n
  · have he : (fun y => PathLaws.Poisson.q n y) =
        (Set.Ici (0 : ℝ)).indicator
          (fun y => Real.exp (-y) * y ^ n.toNat / (n.toNat.factorial : ℝ)) := by
      funext y
      by_cases hy : 0 ≤ y
      · rw [Set.indicator_of_mem (show y ∈ Set.Ici 0 from hy),
          PathLaws.Poisson.q_formula n y hn hy]
      · rw [Set.indicator_of_notMem (show y ∉ Set.Ici 0 from hy),
          PathLaws.Poisson.q, dite_eq_right (fun h => hy h.2)]
    rw [he]
    exact (by fun_prop : Measurable (fun y : ℝ =>
      Real.exp (-y) * y ^ n.toNat / (n.toNat.factorial : ℝ))).indicator measurableSet_Ici
  · have he : (fun y => PathLaws.Poisson.q n y) = 0 := by
      funext y
      exact dite_eq_right (fun h => hn h.1)
    rw [he]
    exact measurable_const

private theorem q_bounds (n : ℤ) (y : ℝ) :
    0 ≤ PathLaws.Poisson.q n y ∧ PathLaws.Poisson.q n y ≤ 1 := by
  classical
  by_cases h : PathLaws.Poisson.poisson_domain n y
  · rw [PathLaws.Poisson.q, dite_eq_left h]
    refine ⟨measureReal_nonneg, ?_⟩
    have : IsProbabilityMeasure (ProbabilityTheory.poissonMeasure ⟨y, h.2⟩) :=
      ProbabilityTheory.instIsProbabilityMeasureNatPoissonMeasure _
    exact measureReal_le_one
  · rw [PathLaws.Poisson.q, dite_eq_right h]
    exact ⟨le_rfl, zero_le_one⟩

private theorem measurable_endpoints {α : Type*} [MeasurableSpace α]
    (k : ℕ) (a b : α) (i : Fin (k + 2)) :
    Measurable (fun v : Fin k → α => PathLaws.Simplex.withEndpoints k a b v i) := by
  unfold PathLaws.Simplex.withEndpoints
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (measurable_const : Measurable (fun _ : Fin k → α => a))
  · simp only [Fin.cons_succ]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Fin.snoc_last] using (measurable_const : Measurable (fun _ : Fin k → α => b))
    · simpa only [Fin.snoc_castSucc] using (measurable_pi_apply j : Measurable (fun v : Fin k → α => v j))

private theorem measurable_levelSimplex (k : ℕ) (m n : ℤ) :
    MeasurableSet (levelSimplex k m n) := Set.to_countable _ |>.measurableSet

private theorem measurable_simplex (k : ℕ) (x y : ℝ) :
    MeasurableSet (PathLaws.Simplex.orderedSimplex k x y) := by
  change MeasurableSet {v | ∀ i j, i < j →
    PathLaws.Simplex.withEndpoints k x y v i < PathLaws.Simplex.withEndpoints k x y v j}
  simp only [Set.ofPred_forall]
  exact .iInter fun i => .iInter fun j => .iInter fun (_ : i < j) =>
      measurableSet_lt (measurable_endpoints k x y i) (measurable_endpoints k x y j)

private theorem measurable_domain (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints) :
    MeasurableSet (sdChaosDomain k mn xy) := by
  change MeasurableSet {z : Fin k → ℤ × ℝ | (fun i => (z i).1) ∈ levelSimplex k mn.1.1 mn.1.2 ∧
    (∀ i j, i < j → (z i).2 < (z j).2) ∧
    ∀ i, xy.1.1 < (z i).2 ∧ (z i).2 < xy.1.2}
  refine ((measurable_levelSimplex k _ _).preimage (by fun_prop)).inter ?_
  refine MeasurableSet.inter ?_ ?_
  · change MeasurableSet {z : Fin k → ℤ × ℝ | ∀ i j, i < j → (z i).2 < (z j).2}
    simp only [Set.ofPred_forall]
    exact .iInter fun i => .iInter fun j => .iInter fun (_ : i < j) =>
        measurableSet_lt (by fun_prop : Measurable (fun z : Fin k → ℤ × ℝ => (z i).2))
          (by fun_prop : Measurable (fun z : Fin k → ℤ × ℝ => (z j).2))
  · change MeasurableSet {z : Fin k → ℤ × ℝ | ∀ i, xy.1.1 < (z i).2 ∧ (z i).2 < xy.1.2}
    simp only [Set.ofPred_forall]
    exact .iInter fun i =>
      (measurableSet_lt measurable_const (by fun_prop :
        Measurable (fun z : Fin k → ℤ × ℝ => (z i).2))).inter
      (measurableSet_lt (by fun_prop : Measurable (fun z : Fin k → ℤ × ℝ => (z i).2))
        measurable_const)

private theorem measurable_kernel (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints) :
    Measurable (sdChaosKernel k mn xy) := by
  apply Measurable.indicator _ (measurable_domain k mn xy)
  apply Finset.measurable_prod
  intro i _
  apply measurable_q.comp (f := fun z : Fin k → ℤ × ℝ =>
    (PathLaws.Simplex.withEndpoints k mn.1.1 mn.1.2 (fun j => (z j).1) i.succ -
      PathLaws.Simplex.withEndpoints k mn.1.1 mn.1.2 (fun j => (z j).1) i.castSucc,
    PathLaws.Simplex.withEndpoints k xy.1.1 xy.1.2 (fun j => (z j).2) i.succ -
      PathLaws.Simplex.withEndpoints k xy.1.1 xy.1.2 (fun j => (z j).2) i.castSucc))
  exact ((measurable_endpoints k _ _ i.succ).comp (by fun_prop) |>.sub
    ((measurable_endpoints k _ _ i.castSucc).comp (by fun_prop))).prodMk
    ((measurable_endpoints k _ _ i.succ).comp (by fun_prop) |>.sub
      ((measurable_endpoints k _ _ i.castSucc).comp (by fun_prop)))

private theorem level_bounds (k : ℕ) (mn : LevelInterval)
    (v : levelSimplex k mn.1.1 mn.1.2) (i : Fin k) :
    mn.1.1 ≤ v.val i ∧ v.val i ≤ mn.1.2 := by
  have h₁ := v.property (show (0 : Fin (k + 2)) ≤ i.castSucc.succ from Fin.zero_le _)
  have h₂ := v.property (show i.castSucc.succ ≤ Fin.last (k + 1) from Fin.le_last _)
  simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_zero, Fin.cons_succ,
    Fin.snoc_castSucc, Fin.cons_last, Fin.snoc_last] using And.intro h₁ h₂

private theorem kernel_bounds (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints)
    (z : Fin k → ℤ × ℝ) : 0 ≤ sdChaosKernel k mn xy z ∧ sdChaosKernel k mn xy z ≤ 1 := by
  classical
  by_cases hz : z ∈ sdChaosDomain k mn xy
  · rw [sdChaosKernel, Set.indicator_of_mem hz]
    exact ⟨Finset.prod_nonneg (fun _ _ => (q_bounds _ _).1),
      Finset.prod_le_one₀ (fun _ _ => (q_bounds _ _).1) (fun _ _ => (q_bounds _ _).2)⟩
  · rw [sdChaosKernel, Set.indicator_of_notMem hz]
    exact ⟨le_rfl, zero_le_one⟩

/-- H `OCYchaos`: the deterministic kernel is square integrable and supported
on the strict ordering of the Brownian coordinates. -/
theorem kernel_memLp (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints) :
    ∃ hK : MemLp (sdChaosKernel k mn xy) 2
        (Measure.pi (fun _ : Fin k => sdNoiseMeasure)),
      GaussianAnalysis.MultipleIntegral.is_ordered_kernel sdNoiseMeasure Prod.snd k
        (hK.toLp (sdChaosKernel k mn xy)) ∧
      Integrable (fun z => sdChaosKernel k mn xy z ^ 2)
        (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) := by
  classical
  let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
  -- The ordered levels and bounded horizontal window give finite support measure.
  let S : Set (Fin k → ℤ × ℝ) := Set.univ.pi (fun _ =>
    Set.Icc mn.1.1 mn.1.2 ×ˢ Set.Icc xy.1.1 xy.1.2)
  have hS : MeasurableSet S := .univ_pi fun _ => measurableSet_Icc.prod measurableSet_Icc
  have hfinite : (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) S ≠ ∞ := by
    dsimp only [S]
    rw [Measure.pi_pi]
    apply ENNReal.prod_ne_top
    intro i _
    rw [sdNoiseMeasure, Measure.prod_prod]
    exact ENNReal.mul_ne_top
      (by rw [Measure.count_apply_finite _ (Set.finite_Icc _ _)]; exact ENNReal.natCast_ne_top _)
      (by exact (measure_Icc_lt_top).ne)
  have hsupp : ∀ z, z ∈ sdChaosDomain k mn xy → z ∈ S := by
    intro z hz i _
    exact ⟨level_bounds k mn ⟨_, hz.1⟩ i, (hz.2.2 i).1.le, (hz.2.2 i).2.le⟩
  have hK : MemLp (sdChaosKernel k mn xy) 2
      (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) := by
    apply (memLp_indicator_const 2 hS (1 : ℝ) (Or.inr hfinite)).mono'
      (measurable_kernel k mn xy).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_bounds k mn xy z).1]
    by_cases hz : z ∈ sdChaosDomain k mn xy
    · rw [Set.indicator_of_mem (hsupp z hz)]
      exact (kernel_bounds k mn xy z).2
    · rw [sdChaosKernel, Set.indicator_of_notMem hz]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  refine ⟨hK, ?_, (memLp_two_iff_integrable_sq
    (measurable_kernel k mn xy).aestronglyMeasurable).mp hK⟩
  -- Passing to L² preserves the pointwise ordered-support property almost everywhere.
  filter_upwards [hK.coeFn_toLp] with z hz hnot
  rw [hz, sdChaosKernel, Set.indicator_of_notMem (fun h => hnot h.2.1)]

private theorem simplex_iff (k : ℕ) (x y : ℝ) (hxy : x < y) (v : Fin k → ℝ) :
    v ∈ PathLaws.Simplex.orderedSimplex k x y ↔
      StrictMono v ∧ ∀ i, x < v i ∧ v i < y := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc]
        using h (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hij))
    · have h₁ := h (show (0 : Fin (k + 2)) < i.castSucc.succ from Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero _))
      have h₂ := h (show i.castSucc.succ < Fin.last (k + 1) from Fin.succ_lt_succ_iff.mpr i.castSucc_lt_last)
      simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_zero, Fin.cons_succ,
        Fin.snoc_castSucc, Fin.cons_last, Fin.snoc_last] using And.intro h₁ h₂
  · rintro ⟨hv, hb⟩
    change StrictMono (Fin.cons x (Fin.snoc v y))
    apply Fin.strictMono_cons.mpr
    constructor
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Fin.snoc_last] using hxy
      · simpa only [Fin.snoc_castSucc] using (hb i).1
    · rw [← Fin.insertNth_last', Fin.strictMono_insertNth_iff]
      exact ⟨hv, fun i _ => (hb i).2, fun i hi => (not_le_of_gt i.castSucc_lt_last hi).elim⟩

private theorem kernel_zero_length (k : ℕ) (hk : 1 ≤ k) (mn : LevelInterval) (x : ℝ) :
    sdChaosKernel k mn ⟨(x, x), le_rfl⟩ = 0 := by
  funext z
  apply Set.indicator_of_notMem
  intro hz
  have h := hz.2.2 (⟨0, hk⟩ : Fin k)
  exact (lt_irrefl x) (h.1.trans h.2)

/-- H `OCYchaos`: between fixed endpoint levels there are finitely many
nondecreasing interior level tuples. -/
theorem finite_levels (k : ℕ) (mn : LevelInterval) :
    (levelSimplex k mn.1.1 mn.1.2).Finite := by
  apply (Set.Finite.pi fun _ : Fin k => Set.finite_Icc mn.1.1 mn.1.2).subset
  intro v hv i _
  exact level_bounds k mn ⟨v, hv⟩ i

/-- H `OCYchaos`: regrouping the noise measure separates the level sum and
the ordered horizontal integral in the squared kernel mass. -/
theorem kernel_sq_integral (k : ℕ) (hk : 1 ≤ k)
    (mn : LevelInterval) (xy : OrderedEndpoints) :
    Integrable (fun z => sdChaosKernel k mn xy z ^ 2)
      (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ∧
    (∀ nv : levelSimplex k mn.1.1 mn.1.2,
      Integrable (poissonSqProduct k mn.1.1 mn.1.2 xy.1.1 xy.1.2 nv)
        (PathLaws.Simplex.simplexMeasure k xy.1.1 xy.1.2)) ∧
    Summable (fun nv : levelSimplex k mn.1.1 mn.1.2 =>
      ∫ yv, poissonSqProduct k mn.1.1 mn.1.2 xy.1.1 xy.1.2 nv yv
        ∂PathLaws.Simplex.simplexMeasure k xy.1.1 xy.1.2) ∧
    (∫ z, sdChaosKernel k mn xy z ^ 2
      ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure)) =
      ∑' nv : levelSimplex k mn.1.1 mn.1.2,
        ∫ yv, poissonSqProduct k mn.1.1 mn.1.2 xy.1.1 xy.1.2 nv yv
          ∂PathLaws.Simplex.simplexMeasure k xy.1.1 xy.1.2 := by
  classical
  let : Fintype (levelSimplex k mn.1.1 mn.1.2) := (finite_levels k mn).fintype
  obtain ⟨_, _, hint⟩ := kernel_memLp k mn xy
  refine ⟨hint, ?_, (hasSum_fintype _).summable, ?_⟩
  · intro nv
    by_cases hxy : xy.1.1 < xy.1.2
    · -- Each level section is an integrable section of the product measure.
      let e := MeasurableEquiv.arrowProdEquivProdArrow ℤ ℝ (Fin k)
      have hmp := measurePreserving_arrowProdEquivProdArrow ℤ ℝ (Fin k)
        (fun _ => Measure.count) (fun _ => volume)
      have hp := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
      change Integrable (fun p : (Fin k → ℤ) × (Fin k → ℝ) =>
        sdChaosKernel k mn xy (fun i => (p.1 i, p.2 i)) ^ 2)
        ((Measure.pi (fun _ : Fin k => Measure.count)).prod volume) at hp
      have hi := ae_iff_of_countable.mp hp.prod_right_ae nv.val (by simp)
      have he : (fun v : Fin k → ℝ => sdChaosKernel k mn xy (fun i => (nv.val i, v i)) ^ 2) =
          (PathLaws.Simplex.orderedSimplex k xy.1.1 xy.1.2).indicator
            (fun v => ∏ i : Fin (k + 1), PathLaws.Poisson.q
              (PathLaws.Simplex.withEndpoints k mn.1.1 mn.1.2 nv.val i.succ -
                PathLaws.Simplex.withEndpoints k mn.1.1 mn.1.2 nv.val i.castSucc)
              (PathLaws.Simplex.withEndpoints k xy.1.1 xy.1.2 v i.succ -
                PathLaws.Simplex.withEndpoints k xy.1.1 xy.1.2 v i.castSucc) ^ 2) := by
        funext v
        have hd : (fun i => (nv.val i, v i)) ∈ sdChaosDomain k mn xy ↔
            v ∈ PathLaws.Simplex.orderedSimplex k xy.1.1 xy.1.2 := by
          simpa only [sdChaosDomain, Set.mem_ofPred_eq, nv.property, true_and,
            GaussianAnalysis.MultipleIntegral.orderedDomain] using
              (simplex_iff k _ _ hxy v).symm
        by_cases hv : v ∈ PathLaws.Simplex.orderedSimplex k xy.1.1 xy.1.2
        · simp only [sdChaosKernel, Set.indicator_of_mem (hd.mpr hv),
            Set.indicator_of_mem hv, Finset.prod_pow]
        · simp only [sdChaosKernel, Set.indicator_of_notMem (mt hd.mp hv),
            Set.indicator_of_notMem hv, zero_pow (by omega : 2 ≠ 0)]
      dsimp only [poissonSqProduct, PathLaws.Simplex.gap, PathLaws.Simplex.simplexMeasure]
      apply (integrableOn_iff_comap_subtypeVal (measurable_simplex k _ _)
        (f := fun v : Fin k → ℝ => ∏ i : Fin (k + 1), PathLaws.Poisson.q
          (PathLaws.Simplex.withEndpoints k mn.1.1 mn.1.2 nv.val i.succ -
            PathLaws.Simplex.withEndpoints k mn.1.1 mn.1.2 nv.val i.castSucc)
          (PathLaws.Simplex.withEndpoints k xy.1.1 xy.1.2 v i.succ -
            PathLaws.Simplex.withEndpoints k xy.1.1 xy.1.2 v i.castSucc) ^ 2)).mp
      apply (integrable_indicator_iff (measurable_simplex k _ _)).mp
      change Integrable ((PathLaws.Simplex.orderedSimplex k xy.1.1 xy.1.2).indicator _)
      rw [← he]
      exact hi
    · have hEq : xy.1.2 = xy.1.1 := le_antisymm (le_of_not_gt hxy) xy.property
      have : IsEmpty (PathLaws.Simplex.orderedSimplex k xy.1.1 xy.1.2) := by
        refine ⟨fun v => ?_⟩
        have h := v.property (show (0 : Fin (k + 2)) < Fin.last (k + 1) from Nat.zero_lt_succ k)
        simp only [PathLaws.Simplex.withEndpoints, Fin.cons_zero, Fin.cons_last,
          Fin.snoc_last, hEq, lt_self_iff_false] at h
      exact (integrable_zero _ _ _).congr (Filter.Eventually.of_forall (fun v => isEmptyElim v))
  · -- Fubini gives the sum; the level support removes all other tuples.
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℤ ℝ (Fin k)
    have hmp := measurePreserving_arrowProdEquivProdArrow ℤ ℝ (Fin k)
      (fun _ => Measure.count) (fun _ => volume)
    have hp := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
    change Integrable (fun p : (Fin k → ℤ) × (Fin k → ℝ) =>
      sdChaosKernel k mn xy (fun i => (p.1 i, p.2 i)) ^ 2)
      ((Measure.pi (fun _ : Fin k => Measure.count)).prod volume) at hp
    have hFub := integral_prod _ hp
    have hsum := integral_countable hp.integral_prod_left
    have hs : Function.support (fun nv : Fin k → ℤ =>
        ∫ v : Fin k → ℝ, sdChaosKernel k mn xy (fun i => (nv i, v i)) ^ 2) ⊆
          levelSimplex k mn.1.1 mn.1.2 := by
      intro nv hnv
      by_contra hv
      apply hnv
      change (∫ v : Fin k → ℝ, sdChaosKernel k mn xy (fun i => (nv i, v i)) ^ 2) = 0
      have hz : (fun v : Fin k → ℝ => sdChaosKernel k mn xy (fun i => (nv i, v i)) ^ 2) = 0 := by
        funext v
        rw [sdChaosKernel, Set.indicator_of_notMem (fun h => hv h.1), zero_pow (by omega : 2 ≠ 0)]
        rfl
      rw [hz]
      exact integral_zero _ _
    calc
      _ = ∫ p : (Fin k → ℤ) × (Fin k → ℝ),
          sdChaosKernel k mn xy (fun i => (p.1 i, p.2 i)) ^ 2
          ∂(Measure.pi (fun _ : Fin k => Measure.count)).prod volume :=
        (hmp.symm.integral_comp' _).symm
      _ = ∫ nv : Fin k → ℤ, (∫ v : Fin k → ℝ,
          sdChaosKernel k mn xy (fun i => (nv i, v i)) ^ 2)
          ∂Measure.pi (fun _ : Fin k => Measure.count) := hFub
      _ = ∑' nv : Fin k → ℤ, ∫ v : Fin k → ℝ,
          sdChaosKernel k mn xy (fun i => (nv i, v i)) ^ 2 := by
        simpa only [Measure.real, Measure.pi_singleton, Measure.count_singleton,
          Finset.prod_const_one, ENNReal.toReal_one, one_smul] using hsum
      _ = ∑' nv : levelSimplex k mn.1.1 mn.1.2, ∫ v : Fin k → ℝ,
          sdChaosKernel k mn xy (fun i => (nv.val i, v i)) ^ 2 :=
        (tsum_subtype_eq_of_support_subset hs).symm
      _ = _ := by
        apply tsum_congr
        intro nv
        simp only [poissonSqProduct, PathLaws.Simplex.gap, PathLaws.Simplex.simplexMeasure]
        rw [integral_subtype_comap (measurable_simplex k xy.1.1 xy.1.2)
          (fun v : Fin k → ℝ => ∏ i : Fin (k + 1), PathLaws.Poisson.q
            (PathLaws.Simplex.withEndpoints k mn.1.1 mn.1.2 nv.val i.succ -
              PathLaws.Simplex.withEndpoints k mn.1.1 mn.1.2 nv.val i.castSucc)
            (PathLaws.Simplex.withEndpoints k xy.1.1 xy.1.2 v i.succ -
              PathLaws.Simplex.withEndpoints k xy.1.1 xy.1.2 v i.castSucc) ^ 2)]
        rw [← integral_indicator (measurable_simplex k xy.1.1 xy.1.2)]
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro v
        by_cases hxy : xy.1.1 < xy.1.2
        · have hd : (fun i => (nv.val i, v i)) ∈ sdChaosDomain k mn xy ↔
              v ∈ PathLaws.Simplex.orderedSimplex k xy.1.1 xy.1.2 := by
            simpa only [sdChaosDomain, Set.mem_ofPred_eq, nv.property, true_and,
              GaussianAnalysis.MultipleIntegral.orderedDomain] using
                (simplex_iff k _ _ hxy v).symm
          by_cases hv : v ∈ PathLaws.Simplex.orderedSimplex k xy.1.1 xy.1.2
          · simp only [sdChaosKernel, Set.indicator_of_mem (hd.mpr hv),
              Set.indicator_of_mem hv, Finset.prod_pow]
          · simp only [sdChaosKernel, Set.indicator_of_notMem (mt hd.mp hv),
              Set.indicator_of_notMem hv, zero_pow (by omega : 2 ≠ 0)]
        · have he : xy.1.2 = xy.1.1 := le_antisymm (le_of_not_gt hxy) xy.property
          have hxyEq : xy = ⟨(xy.1.1, xy.1.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl he)
          have hv : v ∉ PathLaws.Simplex.orderedSimplex k xy.1.1 xy.1.2 := by
            intro hv
            have h := hv (show (0 : Fin (k + 2)) < Fin.last (k + 1) from Nat.zero_lt_succ k)
            simp only [PathLaws.Simplex.withEndpoints, Fin.cons_zero, Fin.cons_last,
              Fin.snoc_last, he, lt_self_iff_false] at h
          rw [Set.indicator_of_notMem hv]
          change sdChaosKernel k mn xy (fun i => (nv.val i, v i)) ^ 2 = 0
          rw [hxyEq, kernel_zero_length k hk]
          exact zero_pow (by omega : 2 ≠ 0)

/-- H `OCYchaos`, KH-E39: order zero is the one endpoint Poisson mass. -/
theorem kernel_zero_order (mn : LevelInterval) (xy : OrderedEndpoints)
    (z : Fin 0 → ℤ × ℝ) :
    sdChaosKernel 0 mn xy z = PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1) := by
  have hz : z ∈ sdChaosDomain 0 mn xy := by
    refine ⟨?_, ?_, fun i => Fin.elim0 i⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact mn.property
      · exact (by decide : ¬ (1 : Fin 2) ≤ 0) hij |>.elim
      · exact le_rfl
    · intro i
      exact Fin.elim0 i
  rw [sdChaosKernel, Set.indicator_of_mem hz]
  change (∏ i : Fin 1, _) = _
  rw [Fin.prod_univ_one]
  rfl

private theorem same_level_product (k : ℕ) (m : ℤ) (xy : OrderedEndpoints)
    (nv : levelSimplex k m m) (v : PathLaws.Simplex.orderedSimplex k xy.1.1 xy.1.2) :
    poissonSqProduct k m m xy.1.1 xy.1.2 nv v =
      PathLaws.Poisson.q 0 (xy.1.2 - xy.1.1) ^ 2 := by
  have hn : nv.val = fun _ => m := by
    funext i
    exact le_antisymm (level_bounds k ⟨(m, m), le_rfl⟩ nv i).2
      (level_bounds k ⟨(m, m), le_rfl⟩ nv i).1
  have he : PathLaws.Simplex.withEndpoints k m m nv.val = fun _ => m := by
    rw [hn]
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.lastCases ?_ (fun _ => ?_) j
    · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last]
    · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc]
  have hs : ∑ i : Fin (k + 1), PathLaws.Simplex.gap k xy.1.1 xy.1.2 v i =
      xy.1.2 - xy.1.1 := by
    let f := PathLaws.Simplex.withEndpoints k xy.1.1 xy.1.2 v.val
    have h₁ := Fin.sum_univ_succ f
    have h₂ := Fin.sum_univ_castSucc f
    have ht : (∑ i : Fin (k + 1), (f i.succ - f i.castSucc)) =
        f (Fin.last (k + 1)) - f 0 := by
      rw [Finset.sum_sub_distrib]
      linear_combination h₂ - h₁
    simpa only [PathLaws.Simplex.gap, f, PathLaws.Simplex.withEndpoints, Fin.cons_zero,
      Fin.cons_last, Fin.snoc_last] using ht
  have hg (i : Fin (k + 1)) : 0 ≤ PathLaws.Simplex.gap k xy.1.1 xy.1.2 v i :=
    (sub_pos.mpr (v.property i.castSucc_lt_succ)).le
  unfold poissonSqProduct
  simp_rw [he, sub_self]
  simp_rw [PathLaws.Poisson.q_formula 0 _ le_rfl (hg _), Int.toNat_zero,
    pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  rw [PathLaws.Poisson.q_formula 0 _ le_rfl (sub_nonneg.mpr xy.property)]
  simp only [Int.toNat_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
    ← Real.exp_nat_mul, Nat.cast_ofNat, mul_neg]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hs]

private theorem kernel_same_level (k : ℕ) (m : ℤ) (xy : OrderedEndpoints) :
    Integrable (fun z => sdChaosKernel k ⟨(m, m), le_rfl⟩ xy z ^ 2)
      (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ∧
    (∫ z, sdChaosKernel k ⟨(m, m), le_rfl⟩ xy z ^ 2
      ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure)) =
      PathLaws.Poisson.q 0 (xy.1.2 - xy.1.1) ^ 2 *
        (xy.1.2 - xy.1.1) ^ k / (k.factorial : ℝ) := by
  obtain ⟨_, _, hi⟩ := kernel_memLp k ⟨(m, m), le_rfl⟩ xy
  refine ⟨hi, ?_⟩
  by_cases hk : k = 0
  · subst k
    simp_rw [kernel_zero_order]
    have hmu : (Measure.pi (fun _ : Fin 0 => sdNoiseMeasure)) Set.univ = 1 := by
      let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
      rw [Measure.pi_univ]
      exact Fin.prod_univ_zero _
    simp only [sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      integral_const, Measure.real, hmu,
      ENNReal.toReal_one, one_smul]
  have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  by_cases hxy : xy.1.1 < xy.1.2
  · have hmass := (kernel_sq_integral k hkpos ⟨(m, m), le_rfl⟩ xy).2.2.2
    rw [hmass]
    let v₀ : levelSimplex k m m := ⟨fun _ => m, by
      have he : PathLaws.Simplex.withEndpoints k m m (fun _ => m) = fun _ => m := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        refine Fin.lastCases ?_ (fun _ => ?_) j
        · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last]
        · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc]
      change Monotone _
      rw [he]
      exact monotone_const⟩
    have hone (nv : levelSimplex k m m) : nv = v₀ := by
      apply Subtype.ext
      funext i
      exact le_antisymm (level_bounds k ⟨(m, m), le_rfl⟩ nv i).2
        (level_bounds k ⟨(m, m), le_rfl⟩ nv i).1
    rw [tsum_eq_single v₀ (fun nv hnv => (hnv (hone nv)).elim)]
    have hp := PathLaws.Simplex.monomial_integral_impl k xy.1.1 xy.1.2 hxy (fun _ => 0)
    have hconst : PathLaws.Simplex.monomialWeight k xy.1.1 xy.1.2 (fun _ => 0) = fun _ => 1 := by
      funext v
      simp only [PathLaws.Simplex.monomialWeight, pow_zero, Finset.prod_const_one]
    rw [hconst] at hp
    simp only [Finset.sum_const_zero, zero_add, Nat.factorial_zero,
      Finset.prod_const_one, Nat.cast_one, mul_one] at hp
    simp_rw [same_level_product]
    rw [← mul_one (PathLaws.Poisson.q 0 (xy.1.2 - xy.1.1) ^ 2)]
    rw [integral_const_mul, hp.2]
    ring
  · have he : xy.1.2 = xy.1.1 := le_antisymm (le_of_not_gt hxy) xy.property
    have hxyEq : xy = ⟨(xy.1.1, xy.1.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl he)
    rw [hxyEq, kernel_zero_length k hkpos]
    simp only [Pi.zero_apply, zero_pow (by omega : 2 ≠ 0), integral_zero,
      sub_self, zero_pow hk, mul_zero, zero_div]

/-- H `OCYchaos`, KH-E39: the exact formulas at zero level gap, zero
horizontal length, and order zero. -/
theorem kernel_boundary_mass :
    (∀ (k : ℕ) (m : ℤ) (xy : OrderedEndpoints),
      Integrable (fun z => sdChaosKernel k ⟨(m, m), le_rfl⟩ xy z ^ 2)
        (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ∧
      (∫ z, sdChaosKernel k ⟨(m, m), le_rfl⟩ xy z ^ 2
        ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure)) =
        PathLaws.Poisson.q 0 (xy.1.2 - xy.1.1) ^ 2 *
          (xy.1.2 - xy.1.1) ^ k / (k.factorial : ℝ)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (mn : LevelInterval) (x : ℝ),
      sdChaosKernel k mn ⟨(x, x), le_rfl⟩ = 0) ∧
    (∀ (mn : LevelInterval) (xy : OrderedEndpoints) (z : Fin 0 → ℤ × ℝ),
      sdChaosKernel 0 mn xy z =
        PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1)) :=
  ⟨kernel_same_level, kernel_zero_length, kernel_zero_order⟩

end ChaosBound
end KPZHorizon

end
