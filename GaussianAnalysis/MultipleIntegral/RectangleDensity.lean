module

public import GaussianAnalysis.Measure.IndicatorApproximation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # Density of finite-measure rectangle indicators

Measurable-set induction and finite-measure exhaustion give the rectangle
approximation used for multiple Wiener–Itô integrals in [BI-6.1].
-/

@[expose] public section
namespace GaussianAnalysis

open MeasureTheory
open scoped ENNReal

/-- Fix a rectangle `R` with sides of finite measure. A closed subspace containing the indicators
of all rectangles with sides of finite measure contains the indicator of `s ∩ R` for every
measurable `s`. -/
private lemma indicatorConstLp_inter_rect_mem {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (k : ℕ) (ν : Measure (Fin k → T))
    (hνR : ∀ B : Fin k → Set T, (∀ i, MeasurableSet (B i)) → (∀ i, μ (B i) ≠ ∞) →
      ν (Set.univ.pi B) ≠ ∞)
    (V : Submodule ℝ (Lp ℝ 2 ν)) (hV : IsClosed (V : Set (Lp ℝ 2 ν)))
    (hgen : ∀ (A : Fin k → Set T) (hA : ∀ i, MeasurableSet (A i)) (_ : ∀ i, μ (A i) ≠ ∞)
      (hAp : ν (Set.univ.pi A) ≠ ∞),
      indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ) ∈ V)
    (B : Fin k → Set T) (hB : ∀ i, MeasurableSet (B i)) (hBf : ∀ i, μ (B i) ≠ ∞) :
    ∀ (s : Set (Fin k → T)) (hs : MeasurableSet s) (h : ν (s ∩ Set.univ.pi B) ≠ ∞),
      indicatorConstLp 2 (hs.inter (MeasurableSet.univ_pi hB)) h (1 : ℝ) ∈ V := by
  have hRm : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi hB
  have hRf : ν (Set.univ.pi B) ≠ ∞ := hνR B hB hBf
  have hRV : indicatorConstLp 2 hRm hRf (1 : ℝ) ∈ V := hgen B hB hBf hRf
  have hfin : ∀ u : Set (Fin k → T), ν (u ∩ Set.univ.pi B) ≠ ∞ :=
    fun u => ne_top_of_le_ne_top hRf (measure_mono Set.inter_subset_right)
  refine MeasurableSpace.induction_on_inter
    (C := fun s hs => ∀ h : ν (s ∩ Set.univ.pi B) ≠ ∞,
      indicatorConstLp 2 (hs.inter hRm) h (1 : ℝ) ∈ V)
    generateFrom_pi.symm isPiSystem_pi ?_ ?_ ?_ ?_
  · -- the empty set
    intro h
    rw [indicatorConstLp_congr_set (Set.empty_inter _) _ MeasurableSet.empty h (by simp),
      indicatorConstLp_empty]
    exact V.zero_mem
  · -- a measurable rectangle
    rintro t ⟨A, hA, rfl⟩ h
    have hA' : ∀ i, MeasurableSet (A i) := fun i => hA i (Set.mem_univ i)
    have hAB : ∀ i, MeasurableSet (A i ∩ B i) := fun i => (hA' i).inter (hB i)
    have hABf : ∀ i, μ (A i ∩ B i) ≠ ∞ :=
      fun i => ne_top_of_le_ne_top (hBf i) (measure_mono Set.inter_subset_right)
    have hset : Set.univ.pi A ∩ Set.univ.pi B = Set.univ.pi (fun i => A i ∩ B i) :=
      Set.pi_inter_distrib.symm
    have hABp : ν (Set.univ.pi (fun i => A i ∩ B i)) ≠ ∞ := hset ▸ h
    rw [indicatorConstLp_congr_set hset _ (MeasurableSet.univ_pi hAB) h hABp]
    exact hgen _ hAB hABf hABp
  · -- complements
    intro t htm ht h
    have h1 := hfin t
    have hdisj : Disjoint (t ∩ Set.univ.pi B) (tᶜ ∩ Set.univ.pi B) :=
      (disjoint_compl_right : Disjoint t tᶜ).mono Set.inter_subset_left Set.inter_subset_left
    have hU := indicatorConstLp_disjoint_union (p := 2) (μ := ν) (htm.inter hRm)
      (htm.compl.inter hRm) h1 h hdisj (1 : ℝ)
    have hR' := indicatorConstLp_congr_set (ν := ν)
      (show (t ∩ Set.univ.pi B) ∪ (tᶜ ∩ Set.univ.pi B) = Set.univ.pi B by
        rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter])
      ((htm.inter hRm).union (htm.compl.inter hRm)) hRm
      (measure_union_ne_top h1 h) hRf (1 : ℝ)
    rw [hR'] at hU
    rw [eq_sub_of_add_eq' hU.symm]
    exact V.sub_mem hRV (ht h1)
  · -- countable disjoint unions
    intro f hfd hfm hf h
    have hgm : ∀ n, MeasurableSet (f n ∩ Set.univ.pi B) := fun n => (hfm n).inter hRm
    have hgd : Pairwise (Function.onFun Disjoint fun n => f n ∩ Set.univ.pi B) :=
      fun m n hmn => (hfd hmn).mono Set.inter_subset_left Set.inter_subset_left
    have hacc_sub : ∀ n, Set.accumulate (fun n => f n ∩ Set.univ.pi B) n ⊆ Set.univ.pi B :=
      fun n => Set.iUnion₂_subset fun m _ => Set.inter_subset_right
    have haccm : ∀ n, MeasurableSet (Set.accumulate (fun n => f n ∩ Set.univ.pi B) n) :=
      fun n => by
        rw [Set.accumulate_def]
        exact MeasurableSet.biUnion (Set.to_countable _) fun m _ => hgm m
    have haccf : ∀ n, ν (Set.accumulate (fun n => f n ∩ Set.univ.pi B) n) ≠ ∞ :=
      fun n => ne_top_of_le_ne_top hRf (measure_mono (hacc_sub n))
    have haccV : ∀ n, indicatorConstLp 2 (haccm n) (haccf n) (1 : ℝ) ∈ V := by
      intro n
      induction n with
      | zero =>
        rw [indicatorConstLp_congr_set (Set.accumulate_zero_nat _) _ (hgm 0) _
          (hfin (f 0))]
        exact hf 0 _
      | succ n ih =>
        have hgf : ν (f (n + 1) ∩ Set.univ.pi B) ≠ ∞ := hfin (f (n + 1))
        have hU := indicatorConstLp_disjoint_union (p := 2) (μ := ν) (haccm n) (hgm (n + 1))
          (haccf n) hgf (Set.disjoint_accumulate hgd (Nat.lt_succ_self n)) (1 : ℝ)
        rw [indicatorConstLp_congr_set (Set.accumulate_succ _ n) _
          ((haccm n).union (hgm (n + 1))) _ (measure_union_ne_top (haccf n) hgf), hU]
        exact V.add_mem ih (hf (n + 1) hgf)
    exact indicatorConstLp_mem_of_monotone V hV _ haccm haccf
      Set.monotone_accumulate _ h
      (by rw [Set.iUnion_accumulate, Set.iUnion_inter]) haccV

/-- A closed subspace of `L²(μ^k)` containing the indicators of all rectangles with sides of finite
measure is the whole space. -/
private lemma eq_top_of_rect_mem {T : Type*} [MeasurableSpace T] (μ : Measure T)
    [SigmaFinite μ] (k : ℕ) (ν : Measure (Fin k → T))
    (hνR : ∀ B : Fin k → Set T, (∀ i, MeasurableSet (B i)) → (∀ i, μ (B i) ≠ ∞) →
      ν (Set.univ.pi B) ≠ ∞)
    (V : Submodule ℝ (Lp ℝ 2 ν)) (hV : IsClosed (V : Set (Lp ℝ 2 ν)))
    (hgen : ∀ (A : Fin k → Set T) (hA : ∀ i, MeasurableSet (A i)) (_ : ∀ i, μ (A i) ≠ ∞)
      (hAp : ν (Set.univ.pi A) ≠ ∞),
      indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ) ∈ V) :
    V = ⊤ := by
  -- every indicator of a measurable set of finite measure lies in `V`
  have hind : ∀ (s : Set (Fin k → T)) (hs : MeasurableSet s) (hsf : ν s ≠ ∞),
      indicatorConstLp 2 hs hsf (1 : ℝ) ∈ V := by
    intro s hs hsf
    have hSm : ∀ n, MeasurableSet (spanningSets μ n) := measurableSet_spanningSets μ
    have hSf : ∀ n, μ (spanningSets μ n) ≠ ∞ := fun n => (measure_spanningSets_lt_top μ n).ne
    have htm : ∀ n, MeasurableSet (s ∩ Set.univ.pi (fun _ : Fin k => spanningSets μ n)) :=
      fun n => hs.inter (MeasurableSet.univ_pi fun _ => hSm n)
    have htf : ∀ n, ν (s ∩ Set.univ.pi (fun _ : Fin k => spanningSets μ n)) ≠ ∞ :=
      fun n => ne_top_of_le_ne_top hsf (measure_mono Set.inter_subset_left)
    have hmono : Monotone fun n => s ∩ Set.univ.pi (fun _ : Fin k => spanningSets μ n) :=
      fun m n hmn => Set.inter_subset_inter_right s
        (Set.pi_mono fun i _ => monotone_spanningSets μ hmn)
    have hunion : ⋃ n, s ∩ Set.univ.pi (fun _ : Fin k => spanningSets μ n) = s := by
      rw [← Set.inter_iUnion,
        Set.iUnion_univ_pi_of_monotone (s := fun _ : Fin k => spanningSets μ)
          (fun _ => monotone_spanningSets μ),
        iUnion_spanningSets, Set.pi_univ, Set.inter_univ]
    exact indicatorConstLp_mem_of_monotone V hV _ htm htf hmono hs hsf hunion
      (fun n => indicatorConstLp_inter_rect_mem μ k ν hνR V hV hgen
        (fun _ => spanningSets μ n) (fun _ => hSm n) (fun _ => hSf n) s hs (htf n))
  rw [eq_top_iff]
  rintro f -
  refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (motive := fun f => f ∈ V) ?_ ?_ hV f
  · intro c s hs hsμ
    rw [Lp.simpleFunc.coe_indicatorConst]
    have hc : indicatorConstLp 2 hs hsμ.ne c = c • indicatorConstLp 2 hs hsμ.ne (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hsμ.ne) (c := c),
        Lp.coeFn_smul c (indicatorConstLp 2 hs hsμ.ne (1 : ℝ)),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hsμ.ne) (c := (1 : ℝ))]
        with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hc]
    exact V.smul_mem c (hind s hs hsμ.ne)
  · intro f g hf hg _ hfV hgV
    exact V.add_mem hfV hgV

/-- Finite-measure rectangle indicators span a dense subspace of product L²,
as used in [BI-6.1]. -/
theorem dense_span_rectangle_indicator {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [SigmaFinite μ] (k : ℕ) :
    Dense (Submodule.span ℝ
      {g : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) |
        ∃ (A : Fin k → Set T) (hA : ∀ i, MeasurableSet (A i))
          (_ : ∀ i, μ (A i) ≠ ∞)
          (hAp : (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi A) ≠ ∞),
          g = indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)} :
      Set (Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  refine eq_top_of_rect_mem μ k (Measure.pi (fun _ : Fin k => μ)) ?_ _
    (Submodule.isClosed_topologicalClosure _) ?_
  · intro B _ hBf
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top (fun i _ => hBf i)
  · intro A hA hAf hAp
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨A, hA, hAf, hAp, rfl⟩)

end GaussianAnalysis
end
