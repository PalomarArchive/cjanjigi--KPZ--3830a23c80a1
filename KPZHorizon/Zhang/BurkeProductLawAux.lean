module

public import KPZHorizon.Zhang.Burke
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.BoundedContinuousFunction
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Bounded tests for the one-corner product law

The weighted scalar laws in Z, `rem:Stein-operators`, give independence
from each coordinate complement. Bounded Borel product tests are then
removed one coordinate at a time in `eq:one-corner-product-law`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped ENNReal NNReal

namespace KPZHorizon.Zhang.CornerProduct

/-- Bounded Borel tests are integrable under a probability law;
Z, `eq:one-corner-product-law`. -/
theorem integrable_bounded {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → ℝ)
    (hg : Measurable g) (hb : ∃ C : ℝ, ∀ ω, |g ω| ≤ C) : Integrable g P := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨hg.aestronglyMeasurable, .of_bounded (.of_forall fun ω => by
    simpa only [Real.norm_eq_abs] using hC ω)⟩

/-- Indicator weights in the weighted scalar characterization give the scalar
law and independence from the complement; Z, `rem:Stein-operators`.
No division by a weighted mass is used. -/
theorem law_and_indep_of_weighted {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → E) (X : Ω → ℝ)
    (hY : Measurable Y) (hX : Measurable X) (ν : Measure ℝ)
    (hw : ∀ (h : E → ℝ), Measurable h → (∀ z, 0 ≤ h z) →
      (∃ C : ℝ, ∀ z, h z ≤ C) →
      Integrable (fun ω => h (Y ω)) P ∧
      (P.withDensity (fun ω => ENNReal.ofReal (h (Y ω)))).map X =
        ENNReal.ofReal (∫ ω, h (Y ω) ∂P) • ν) :
    HasLaw X ν P ∧ IndepFun Y X P := by
  -- The constant weight identifies the unweighted marginal.
  have hmap : P.map X = ν := by
    have he := (hw (fun _ => 1) measurable_const (fun _ => zero_le_one)
      ⟨1, fun _ => le_rfl⟩).2
    simpa [integral_const] using he
  refine ⟨⟨hX.aemeasurable, hmap⟩, ?_⟩
  -- An indicator weight identifies every measurable rectangle.
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have he := (hw (A.indicator (fun _ => 1)) (measurable_const.indicator hA)
    (fun z => indicator_nonneg (fun _ _ => zero_le_one) z)
    ⟨1, fun z => by
      by_cases hz : z ∈ A
      · simp only [indicator_of_mem hz, le_refl]
      · simp only [indicator_of_notMem hz, zero_le_one]⟩).2
  have hden : (fun ω => ENNReal.ofReal (A.indicator (fun _ => (1 : ℝ)) (Y ω))) =
      (Y ⁻¹' A).indicator (1 : Ω → ℝ≥0∞) := by
    funext ω
    by_cases hω : Y ω ∈ A
    · rw [indicator_of_mem hω, indicator_of_mem (show ω ∈ Y ⁻¹' A from hω)]
      exact ENNReal.ofReal_one
    · rw [indicator_of_notMem hω, indicator_of_notMem (show ω ∉ Y ⁻¹' A from hω)]
      exact ENNReal.ofReal_zero
  have hint : (∫ ω, A.indicator (fun _ => (1 : ℝ)) (Y ω) ∂P) =
      P.real (Y ⁻¹' A) := by
    change (∫ ω, (Y ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω ∂P) = _
    exact integral_indicator_one (hY hA)
  rw [hden, withDensity_indicator_one (hY hA), hint, ofReal_measureReal] at he
  have heB := congrArg (fun μ : Measure ℝ => μ B) he
  rw [Measure.map_apply hX hB, Measure.restrict_apply (hX hB),
    Measure.smul_apply, smul_eq_mul] at heB
  rw [← hmap, Measure.map_apply hX hB] at heB
  rw [inter_comm] at heB
  exact heB

/-- Bounds multiply for the Borel tests in Z, `eq:one-corner-product-law`. -/
theorem bounded_mul {E : Type*} (f g : E → ℝ)
    (hf : ∃ C : ℝ, ∀ z, |f z| ≤ C) (hg : ∃ C : ℝ, ∀ z, |g z| ≤ C) :
    ∃ C : ℝ, ∀ z, |f z * g z| ≤ C := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨|C| * |D|, fun z => by
    rw [abs_mul]
    exact mul_le_mul ((hC z).trans (le_abs_self C))
      ((hD z).trans (le_abs_self D)) (abs_nonneg _) (abs_nonneg _)⟩

/-- Finite products of the bounded Borel factors remain bounded;
Z, `eq:one-corner-product-law`. -/
theorem bounded_prod {E ι : Type*} (S : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i, ∃ C : ℝ, ∀ z, |f i z| ≤ C) :
    ∃ C : ℝ, ∀ z, |∏ i ∈ S, f i z| ≤ C := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun _ => by simp only [Finset.prod_empty, abs_one, le_refl]⟩
  | @insert i S hi ih =>
    simpa only [Finset.prod_insert hi] using bounded_mul (f i) _ (hf i) ih

/-- Remove successive lower coordinates using their independence from the
complement, including the empty product; Z, `eq:one-corner-product-law`.
Integrable factors give an integrable product and the expectation identity. -/
theorem integral_product_complements {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → E) (X : Ω → Fin n → ℝ)
    (hY : Measurable Y) (hX : Measurable X)
    (hind : ∀ j : Fin n,
      IndepFun (fun ω => (Y ω, fun i : {i : Fin n // i ≠ j} => X ω i.val))
        (fun ω => X ω j) P)
    (k : E → ℝ) (hk : Measurable k) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, Measurable (f j)) (S : Finset (Fin n))
    (hki : Integrable (fun ω => k (Y ω)) P)
    (hfi : ∀ j, Integrable (fun ω => f j (X ω j)) P) :
    Integrable (fun ω => k (Y ω) * ∏ j ∈ S, f j (X ω j)) P ∧
    (∫ ω, k (Y ω) * ∏ j ∈ S, f j (X ω j) ∂P) =
      (∫ ω, k (Y ω) ∂P) * ∏ j ∈ S, ∫ ω, f j (X ω j) ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨by simpa only [Finset.prod_empty, mul_one] using hki,
      by simp only [Finset.prod_empty, mul_one]⟩
  | @insert j S hj ih =>
    -- The remaining product is a measurable function of the complement.
    let q : E × ({i : Fin n // i ≠ j} → ℝ) → ℝ := fun z =>
      k z.1 * ∏ i : S, f i.val (z.2 ⟨i.val, by
        intro hij
        exact hj (hij ▸ i.property)⟩)
    have hq : Measurable q := hk.comp measurable_fst |>.mul
      (Finset.measurable_prod Finset.univ fun i _ => (hf i.val).comp
        ((measurable_pi_apply _).comp measurable_snd))
    have hc : Measurable (fun ω =>
        (Y ω, fun i : {i : Fin n // i ≠ j} => X ω i.val)) :=
      hY.prodMk (Measurable.of_eval fun i => (measurable_pi_apply i.val).comp hX)
    have he := (hind j).integral_comp_mul_comp hc.aemeasurable
      ((measurable_pi_apply j).comp hX).aemeasurable hq.aestronglyMeasurable
      (hf j).aestronglyMeasurable
    have hqeq (ω : Ω) : q (Y ω, fun i : {i : Fin n // i ≠ j} => X ω i.val) =
        k (Y ω) * ∏ i ∈ S, f i (X ω i) := by
      dsimp only [q]
      exact congrArg (fun r => k (Y ω) * r)
        (Finset.prod_coe_sort S (fun i => f i (X ω i)))
    change (∫ ω, q (Y ω, fun i : {i : Fin n // i ≠ j} => X ω i.val) *
      f j (X ω j) ∂P) =
      (∫ ω, q (Y ω, fun i : {i : Fin n // i ≠ j} => X ω i.val) ∂P) *
        ∫ ω, f j (X ω j) ∂P at he
    simp_rw [hqeq] at he
    -- Independence preserves integrability when the next factor is inserted.
    have hiq : Integrable (fun ω =>
        q (Y ω, fun i : {i : Fin n // i ≠ j} => X ω i.val)) P := by
      simpa only [hqeq] using ih.1
    have hi := ((hind j).comp hq (hf j)).integrable_mul hiq (hfi j)
    refine ⟨?_, ?_⟩
    · apply hi.congr
      apply Eventually.of_forall
      intro ω
      change q (Y ω, fun i : {i : Fin n // i ≠ j} => X ω i.val) * f j (X ω j) =
        k (Y ω) * ∏ i ∈ insert j S, f i (X ω i)
      rw [hqeq, Finset.prod_insert hj]
      ring
    · rw [ih.2] at he
      rw [Finset.prod_insert hj]
      calc
        _ = ∫ ω, (k (Y ω) * ∏ i ∈ S, f i (X ω i)) * f j (X ω j) ∂P := by
          apply integral_congr_ae
          exact Eventually.of_forall fun _ => by
            dsimp only
            rw [Finset.prod_insert hj]
            ring
        _ = _ := he.trans (by ring)

/-- The coordinate-complement independence in Z, `rem:Stein-operators`,
gives mutual independence by induction on measurable rectangles. -/
theorem iIndep_of_complements {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → E) (X : Ω → Fin n → ℝ)
    (hind : ∀ j : Fin n,
      IndepFun (fun ω => (Y ω, fun i : {i : Fin n // i ≠ j} => X ω i.val))
        (fun ω => X ω j) P) :
    iIndepFun (fun j ω => X ω j) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S D hD
  induction S using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ,
      measure_univ, Finset.prod_empty]
  | @insert j S hj ih =>
    have hjD := hD j (Finset.mem_insert_self j S)
    have hSD : ∀ i ∈ S, MeasurableSet (D i) :=
      fun i hi => hD i (Finset.mem_insert_of_mem hi)
    let A : Set (E × ({i : Fin n // i ≠ j} → ℝ)) :=
      ⋂ i : S, (fun z => z.2 ⟨i.val, by
        intro hij; exact hj (hij ▸ i.property)⟩) ⁻¹' D i.val
    have hA : MeasurableSet A := MeasurableSet.iInter fun i =>
      ((measurable_pi_apply _).comp measurable_snd) (hSD i.val i.property)
    have hpre : (fun ω => (Y ω, fun i : {i : Fin n // i ≠ j} => X ω i.val)) ⁻¹' A =
        ⋂ i ∈ S, (fun ω => X ω i) ⁻¹' D i := by
      ext ω
      simp only [A, mem_preimage, mem_iInter, Subtype.forall]
    have he := (hind j).measure_inter_preimage_eq_mul A (D j) hA hjD
    rw [hpre, ih hSD] at he
    rw [mul_comm] at he
    rw [Finset.prod_insert hj, ← he, inter_comm]
    congr 1
    ext ω
    simp only [mem_iInter, Finset.mem_insert, forall_eq_or_imp, mem_preimage,
      mem_inter_iff]

/-- The remaining lower vector is independent of the upper data and ratio;
Z, `eq:one-corner-product-law`. Product tests determine the finite vector law. -/
theorem indep_vector_of_complements {Ω E : Type*}
    [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [HasOuterApproxClosed E] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → E) (X : Ω → Fin n → ℝ)
    (hY : Measurable Y) (hX : Measurable X)
    (hind : ∀ j : Fin n,
      IndepFun (fun ω => (Y ω, fun i : {i : Fin n // i ≠ j} => X ω i.val))
        (fun ω => X ω j) P) : IndepFun Y X P := by
  apply indepFun_pi_of_prod_bcf hY.aemeasurable
    (fun j => ((measurable_pi_apply j).comp hX).aemeasurable)
  intro k f
  have hki := integrable_bounded P (fun ω => k (Y ω)) (k.continuous.measurable.comp hY)
    ⟨‖k‖, fun ω => by simpa only [Real.norm_eq_abs] using k.norm_coe_le_norm (Y ω)⟩
  have hfi (j : Fin n) := integrable_bounded P (fun ω => f j (X ω j))
    ((f j).continuous.measurable.comp ((measurable_pi_apply j).comp hX))
    ⟨‖f j‖, fun ω => by
      simpa only [Real.norm_eq_abs] using (f j).norm_coe_le_norm (X ω j)⟩
  have he := (integral_product_complements P Y X hY hX hind k k.continuous.measurable
    (fun j => f j) (fun j => (f j).continuous.measurable) Finset.univ hki hfi).2
  have hprod := (integral_product_complements P Y X hY hX hind (fun _ => 1)
    measurable_const (fun j => f j) (fun j => (f j).continuous.measurable) Finset.univ
    (integrable_const 1) hfi).2
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at hprod
  simpa only [Function.comp_apply, Pi.mul_apply, Finset.prod_apply, one_mul,
    integral_const, probReal_univ, smul_eq_mul] using he.trans (by rw [hprod])

/-- Every finite set of times lies in a strictly increasing mesh beginning
at zero; Z, `cor:Burke`, finite-dimensional step. -/
theorem exists_mesh (I : Finset ℝ≥0) :
    ∃ (m : ℕ) (b : Fin (m + 1) → ℝ≥0), StrictMono b ∧ b 0 = 0 ∧
      ∃ v : I → Fin (m + 1), ∀ t, b (v t) = t.val := by
  classical
  let S := insert (0 : ℝ≥0) I
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by omega⟩
  let e := S.orderIsoOfFin hm
  let b : Fin (m + 1) → ℝ≥0 := fun j => (e j).val
  have hb : StrictMono b := (S.orderEmbOfFin hm).strictMono
  have he (t : S) : b (e.symm t) = t.val := congrArg Subtype.val (e.apply_symm_apply t)
  have hb0 : b 0 = 0 := by
    apply le_antisymm
    · have hle := hb.monotone (Fin.zero_le (e.symm ⟨0, Finset.mem_insert_self _ _⟩))
      exact hle.trans_eq (he ⟨0, Finset.mem_insert_self _ _⟩)
    · exact zero_le
  exact ⟨m, b, hb, hb0,
    fun t => e.symm ⟨t.val, Finset.mem_insert_of_mem t.property⟩,
    fun t => he ⟨t.val, Finset.mem_insert_of_mem t.property⟩⟩

/-- Summing consecutive increments recovers a mesh evaluation;
Z, `cor:Burke`, finite-dimensional step. -/
theorem partialSum_increments {m : ℕ} (w : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    Fin.partialSum (fun i : Fin m => w i.succ - w i.castSucc) j = w j - w 0 := by
  induction j using Fin.inductionOn with
  | zero => simp only [Fin.partialSum_zero, sub_self]
  | succ j ih => rw [Fin.partialSum_succ, ih]; ring

/-- The reconstruction from consecutive increments is measurable;
Z, `cor:Burke`, finite-dimensional step. -/
theorem measurable_partialSum {m : ℕ} (j : Fin (m + 1)) :
    Measurable (fun x : Fin m → ℝ => Fin.partialSum x j) := by
  induction j using Fin.inductionOn with
  | zero => simpa only [Fin.partialSum_zero] using (measurable_const (a := (0 : ℝ)))
  | succ j ih =>
    have he : (fun x : Fin m → ℝ => Fin.partialSum x j.succ) =
        (fun x => Fin.partialSum x j.castSucc) + (fun x => x j) := by
      funext x
      exact Fin.partialSum_succ x j
    rw [he]
    exact ih.add (measurable_pi_apply j)

/-- Lower free-energy increments recover the lower horizontal process;
Z, `cor:Burke`, `eq:bottom-process`. -/
theorem partialSum_lowerVariables_eq_bottomProcess {β : PositiveReal} {φ : ℝ → ℝ} {m : ℕ}
    (M : Model β φ) (c : ℝ) (b : Fin (m + 1) → ℝ≥0) (hb0 : b 0 = 0)
    (j : Fin (m + 1)) :
    Fin.partialSum (lowerVariables M (fun i => c + (b i).val)) j =
      bottomProcess M c (b j) := by
  have he := partialSum_increments (fun i => F M 0 (c + (b i).val) 0) j
  change Fin.partialSum (fun i : Fin m =>
    F M 0 (c + (b i.succ).val) 0 - F M 0 (c + (b i.castSucc).val) 0) j = _
  rw [he, hb0]
  change F M 0 (c + (b j).val) 0 - F M 0 (c + (0 : ℝ)) 0 =
    F M 0 (c + (b j).val) 0 - F M 0 c 0
  rw [add_zero]

/-- Upper evaluations are measurable functions of positive-time increments,
with the zero-time value recovered by pinning; Z, `eq:upper-path-variables`. -/
theorem upper_evaluations {β : PositiveReal} {φ : ℝ → ℝ} (c : ℝ) (I : Finset ℝ≥0) :
    ∃ (p : ℕ) (t : Fin p → ℝ≥0), (∀ i, 0 < t i) ∧
      ∃ r : (Fin p → ℝ) → (I → ℝ), Measurable r ∧
        ∀ M : Model β φ, r (upperVariables M c (fun _ => 0) t) =
          fun i => topProcess M c i.val := by
  classical
  let S := I.erase 0
  let e := Fintype.equivFin S
  let t : Fin (Fintype.card S) → ℝ≥0 := fun i => (e.symm i).val
  have ht (i) : 0 < t i := by
    exact pos_iff_ne_zero.mpr (Finset.mem_erase.mp (e.symm i).property).1
  let r : (Fin (Fintype.card S) → ℝ) → I → ℝ := fun x i =>
    if hi : i.val = 0 then 0 else x (e ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩)
  have hr : Measurable r := by
    apply Measurable.of_eval
    intro i
    dsimp only [r]
    split_ifs
    · exact measurable_const
    · exact measurable_pi_apply _
  refine ⟨Fintype.card S, t, ht, r, hr, ?_⟩
  intro M
  funext i
  dsimp only [r]
  split_ifs with hi
  · rw [hi]
    change 0 = M.val 1 c - M.val 1 (c - (0 : ℝ))
    rw [sub_zero, sub_self]
  · change topProcess M c (t (e ⟨i.val, _⟩)) - topProcess M c 0 = _
    simp only [t, Equiv.symm_apply_apply]
    change topProcess M c i.val - (M.val 1 c - M.val 1 (c - (0 : ℝ))) = _
    rw [sub_zero, sub_self, sub_zero]

end KPZHorizon.Zhang.CornerProduct
