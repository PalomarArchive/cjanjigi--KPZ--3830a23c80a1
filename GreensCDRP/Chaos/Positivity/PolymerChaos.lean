module

public import GreensCDRP.Chaos.Positivity.PolymerObjects
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
import GreensCDRP.Chaos.Positivity.PolymerCells
import GreensCDRP.Chaos.Positivity.PolymerBridges
import RandomWalk.Counting
import Mathlib.Tactic

/-!
# Run 093 intake: pos_Q1

The linear polymer partition function admits a finite Wiener chaos expansion.

Origin: Run 090 (drafting), audited in Run 093 (group IPDb)
-/

open MeasureTheory RandomWalk Filter Topology
open scoped BigOperators ENNReal

public section

namespace GreensCDRP

/-! ### The deterministic expansion -/

/-- A polymer site lies in the time range `1 ≤ i ≤ N`. -/
private theorem fst_mem_Icc_of_mem_polymerIndices {n : ℕ} {s : ℕ × ℤ}
    (hs : s ∈ polymerIndices n) : 1 ≤ s.1 ∧ s.1 ≤ polymerLength n := by
  simp only [polymerIndices, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_filter] at hs
  obtain ⟨i, hi, z, -, rfl⟩ := hs
  exact hi

/-- For a fixed bridge, the subsets of `{1, …, N-1}` of size `k` correspond to the admissible
site tuples of length `k` that the bridge visits. -/
private theorem sum_powersetCard_eq_sum_tuples (n : ℕ) (x : ℕ × ℤ → ℝ)
    {e : Fin (polymerLength n) → Bool} (he : e ∈ walkBridges (polymerLength n)) (k : ℕ) :
    ∑ t ∈ Finset.powersetCard k (Finset.Icc 1 (polymerLength n - 1)),
        ∏ i ∈ t, x (i, walkPosition e i) =
      ∑ a ∈ (Finset.univ : Finset (Fin k → ↥(polymerIndices n))).filter
          (fun a => ((∀ j, (a j).val.1 < polymerLength n) ∧
            StrictMono (fun j => (a j).val.1)) ∧
            ∀ j, walkPosition e (a j).val.1 = (a j).val.2),
        ∏ j, x (a j).val := by
  classical
  have hmem : ∀ t ∈ Finset.powersetCard k (Finset.Icc 1 (polymerLength n - 1)),
      ∀ (h : t.card = k) (j : Fin k),
        (t.orderEmbOfFin h j, walkPosition e (t.orderEmbOfFin h j)) ∈ polymerIndices n := by
    intro t ht h j
    have hsub := (Finset.mem_powersetCard.1 ht).1 (t.orderEmbOfFin_mem h j)
    rw [Finset.mem_Icc] at hsub
    exact mem_polymerIndices_of_mem_walkBridges he hsub.1 (by omega)
  symm
  refine Finset.sum_bij'
    (fun a _ => Finset.univ.image (fun j => (a j).val.1))
    (fun t ht => fun j => ⟨(t.orderEmbOfFin (Finset.mem_powersetCard.1 ht).2 j,
      walkPosition e (t.orderEmbOfFin (Finset.mem_powersetCard.1 ht).2 j)),
        hmem t ht (Finset.mem_powersetCard.1 ht).2 j⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨-, ⟨hlt, hmono⟩, -⟩ := ha
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨j, -, rfl⟩ := hi
      have h1 := (fst_mem_Icc_of_mem_polymerIndices (a j).2).1
      have h2 := hlt j
      rw [Finset.mem_Icc]
      omega
    · rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  · intro t ht
    have hsub := (Finset.mem_powersetCard.1 ht).1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨fun j => ?_, (t.orderEmbOfFin _).strictMono⟩, fun j => rfl⟩
    have := Finset.mem_Icc.1 (hsub (t.orderEmbOfFin_mem (Finset.mem_powersetCard.1 ht).2 j))
    have hN : 2 ≤ polymerLength n := by unfold polymerLength; omega
    show t.orderEmbOfFin _ j < polymerLength n
    omega
  · intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨-, ⟨-, hmono⟩, hpass⟩ := ha
    have hcard : (Finset.univ.image (fun j => (a j).val.1)).card = k := by
      rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
    have hu := Finset.orderEmbOfFin_unique hcard
      (fun j => Finset.mem_image_of_mem (fun j => (a j).val.1) (Finset.mem_univ j)) hmono
    funext j
    apply Subtype.ext
    have h1 : (Finset.univ.image (fun j => (a j).val.1)).orderEmbOfFin hcard j = (a j).val.1 :=
      (congrFun hu j).symm
    refine Prod.ext ?_ ?_
    · exact h1
    · show walkPosition e (((Finset.univ.image (fun j => (a j).val.1)).orderEmbOfFin hcard) j) =
        (a j).val.2
      rw [h1, hpass j]
  · intro t ht
    exact Finset.image_orderEmbOfFin_univ t _
  · intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨-, ⟨-, hmono⟩, hpass⟩ := ha
    rw [Finset.prod_image (fun j _ j' _ h => hmono.injective h)]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [hpass j]

open Classical in
/-- The deterministic expansion of the linear partition function: the interior product,
expanded over subsets of `{1, …, N-1}` and regrouped by size into the admissible site tuples,
each weighted by the probability that a uniform bridge visits it. -/
private theorem polymerLinearPartition_eq_sum_tuples (n : ℕ) (l : ℝ) (x : ℕ × ℤ → ℝ) :
    polymerLinearPartition n l x =
      ∑ k ∈ Finset.range (polymerLength n), l ^ k *
        ∑ a : Fin k → ↥(polymerIndices n),
          if (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1) then
            walkVisitProbability (polymerLength n) k (fun j => (a j).val.1)
              (fun j => (a j).val.2) * ∏ j, x (a j).val
          else 0 := by
  have hN : 2 ≤ polymerLength n := by unfold polymerLength; omega
  have hper : ∀ e ∈ walkBridges (polymerLength n),
      ∏ i ∈ Finset.Icc 1 (polymerLength n - 1), (1 + l * x (i, walkPosition e i)) =
        ∑ k ∈ Finset.range (polymerLength n), l ^ k *
          ∑ a : Fin k → ↥(polymerIndices n),
            if ((∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1)) ∧
                ∀ j, walkPosition e (a j).val.1 = (a j).val.2 then
              ∏ j, x (a j).val
            else 0 := by
    intro e he
    rw [Finset.prod_one_add, Finset.sum_powerset, Nat.card_Icc,
      show polymerLength n - 1 + 1 - 1 + 1 = polymerLength n by omega]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hc : ∀ t ∈ Finset.powersetCard k (Finset.Icc 1 (polymerLength n - 1)),
        ∏ i ∈ t, l * x (i, walkPosition e i) = l ^ k * ∏ i ∈ t, x (i, walkPosition e i) := by
      intro t ht
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 ht).2]
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, sum_powersetCard_eq_sum_tuples n x he k,
      Finset.sum_filter]
  have hvis : ∀ k (a : Fin k → ↥(polymerIndices n)),
      (if (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1) then
          walkVisitProbability (polymerLength n) k (fun j => (a j).val.1)
            (fun j => (a j).val.2) * ∏ j, x (a j).val
        else 0) =
        (∑ e ∈ walkBridges (polymerLength n),
          if ((∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1)) ∧
              ∀ j, walkPosition e (a j).val.1 = (a j).val.2 then
            ∏ j, x (a j).val
          else 0) / (walkBridges (polymerLength n)).card := by
    intro k a
    by_cases hadm : (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1)
    · rw [ite_eq_left hadm, walkVisitProbability_eq_card_div _ _ _ _
        hadm.2.monotone (fun j => (hadm.1 j).le)]
      have h1 : ∀ e : Fin (polymerLength n) → Bool,
          (((∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1)) ∧
            ∀ j, walkPosition e (a j).val.1 = (a j).val.2) ↔
            ∀ j, walkPosition e (a j).val.1 = (a j).val.2 := fun _ => and_iff_right hadm
      simp_rw [h1]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
    · rw [ite_eq_right hadm]
      simp [hadm]
  unfold polymerLinearPartition
  rw [Finset.expect_eq_sum_div_card, Finset.sum_congr rfl hper, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl (fun a _ => (hvis k a).symm)

/-! ### The kernels as finite sums of product indicators -/

/-- The product of the cells of a tuple of sites has finite area. -/
private theorem volume_pi_polymerCell_ne_top (n k : ℕ) (τ : ℝ) (a : Fin k → ℕ × ℤ) :
    volume (Set.univ.pi (fun j => polymerCell n τ (a j))) ≠ ∞ := by
  rw [volume_pi_pi]
  exact ENNReal.prod_ne_top (fun j _ => volume_polymerCell_ne_top n τ (a j))

/-- The class of the indicator of the product of the cells of a tuple of sites. -/
private noncomputable def polymerCellProductLp (n k : ℕ) (τ : ℝ) (a : Fin k → ℕ × ℤ) :
    Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) :=
  indicatorConstLp 2 (MeasurableSet.univ_pi (fun j => measurableSet_polymerCell n τ (a j)))
    (volume_pi_polymerCell_ne_top n k τ a) (1 : ℝ)

open Classical in
/-- The coefficient of an admissible tuple in the discrete kernel. -/
private noncomputable def polymerTupleCoeff (n k : ℕ) (τ : ℝ)
    (a : Fin k → ↥(polymerIndices n)) : ℝ :=
  if (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1) then
    walkVisitProbability (polymerLength n) k (fun j => (a j).val.1) (fun j => (a j).val.2) /
      (2 * Real.sqrt (polymerMesh n τ)) ^ k
  else 0

/-- The indicator of a product set is the product of the indicators. -/
private theorem indicator_univ_pi_one {k : ℕ} (A : Fin k → Set (ℝ × ℝ))
    (q : Fin k → ℝ × ℝ) :
    (Set.univ.pi A).indicator (fun _ => (1 : ℝ)) q =
      ∏ j, (A j).indicator (fun _ => (1 : ℝ)) (q j) := by
  by_cases h : q ∈ Set.univ.pi A
  · rw [Set.indicator_of_mem h]
    exact (Finset.prod_eq_one (fun j _ => Set.indicator_of_mem ((Set.mem_univ_pi.1 h) j) _)).symm
  · rw [Set.indicator_of_notMem h]
    obtain ⟨j, hj⟩ : ∃ j, q j ∉ A j :=
      not_forall.1 (fun hc => h (Set.mem_univ_pi.2 hc))
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm

/-- Every discrete kernel, order zero included, is the sum over tuples of its coefficient times
the indicator of the product of the cells. -/
private theorem polymerKernel_eq_sum (n k : ℕ) (τ : ℝ) :
    polymerKernel n k τ = fun q => ∑ a : Fin k → ↥(polymerIndices n),
      polymerTupleCoeff n k τ a *
        (Set.univ.pi (fun j => polymerCell n τ (a j).val)).indicator (fun _ => (1 : ℝ)) q := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · funext q
    rw [Fintype.sum_unique]
    have hB : (walkBridges (polymerLength n)).Nonempty :=
      walkBridges_nonempty (even_polymerLength n)
    have hBc : ((walkBridges (polymerLength n)).card : ℝ) ≠ 0 := by
      exact_mod_cast hB.card_pos.ne'
    have hadm : (∀ j : Fin 0,
        ((default : Fin 0 → ↥(polymerIndices n)) j).val.1 < polymerLength n) ∧
        StrictMono (fun j : Fin 0 => ((default : Fin 0 → ↥(polymerIndices n)) j).val.1) :=
      ⟨fun j => j.elim0, fun j _ _ => j.elim0⟩
    have hw : walkVisitProbability (polymerLength n) 0
        (fun j => ((default : Fin 0 → ↥(polymerIndices n)) j).val.1)
        (fun j => ((default : Fin 0 → ↥(polymerIndices n)) j).val.2) = 1 := by
      rw [walkVisitProbability_eq_card_div _ _ _ _ (fun j _ _ => j.elim0) (fun j => j.elim0),
        Finset.filter_true_of_mem (fun _ _ j => j.elim0), div_self hBc]
    unfold polymerTupleCoeff
    rw [ite_eq_left hadm, hw, pow_zero, div_one, one_mul,
      Set.indicator_of_mem (Set.mem_univ_pi.2 (fun j => j.elim0))]
    rfl
  · unfold polymerKernel
    rw [ite_eq_right hk.ne']
    funext q
    refine Finset.sum_congr rfl (fun a _ => ?_)
    unfold polymerTupleCoeff
    rw [indicator_univ_pi_one]
    split_ifs <;> simp

/-! ### Lp bookkeeping -/

/-- A finite linear combination of classes is represented by the same combination of
representatives. -/
private theorem coeFn_sum_smul {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    (⇑(∑ i ∈ s, c i • f i) : α → ℝ) =ᵐ[μ] fun x => ∑ i ∈ s, c i * f i x := by
  have h := (Filter.eventually_all_finset s).2 (fun i _ => Lp.coeFn_smul (c i) (f i))
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun i => c i • f i), h] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl (fun i hi => by rw [h2 i hi]; rfl)

/-- The normalization `λ / √v = β / (2√ε)` for `τ > 0`. -/
private theorem polymerCoupling_mul_inv_sqrt (n : ℕ) (τ β : ℝ) (hτ : 0 < τ) :
    polymerCoupling n τ β * (Real.sqrt (polymerCellVolume n τ))⁻¹ =
      β / (2 * Real.sqrt (polymerMesh n τ)) := by
  rw [← div_eq_mul_inv]
  have hN : (0 : ℝ) < (polymerLength n : ℝ) := by unfold polymerLength; positivity
  have hε : 0 < polymerMesh n τ := div_pos hτ hN
  set ε := polymerMesh n τ with hεdef
  have hv : Real.sqrt (polymerCellVolume n τ) = Real.sqrt 2 * ε ^ (3 / 4 : ℝ) := by
    rw [polymerCellVolume, ← hεdef, Real.sqrt_mul (by norm_num),
      Real.sqrt_eq_rpow (ε ^ (3 / 2 : ℝ)), ← Real.rpow_mul hε.le]
    norm_num
  have h14 : ε ^ (3 / 4 : ℝ) = ε ^ (1 / 4 : ℝ) * ε ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hε]; norm_num
  have hq : 0 < ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
  have hsq : Real.sqrt ε = ε ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow ε
  rw [hv, h14, polymerCoupling, ← hεdef, hsq]
  have hh : 0 < ε ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hε _
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-! ### The chaos expansion -/

/-- Every family of classes representing the literal kernels gives the same finite expansion.
Order zero is included and the supplied integral family is characterized at every order. -/
theorem polymerLinearPartition_chaos_expansion :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
    IsWhiteNoise P W →
    ∀ I : (k : ℕ) →
      (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
    (∀ k, IsMultipleWienerIntegral P W k (I k)) →
    ∀ (n : ℕ) (τ β : ℝ), 0 < τ →
      MemLp (fun ω => polymerLinearPartition n (polymerCoupling n τ β)
        (fun j => W (polymerCellLp n τ j) ω)) 2 P ∧
      ∀ g : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
      (∀ k, k < polymerLength n →
        (g k : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume] polymerKernel n k τ) →
      ∃ Q : Lp ℝ 2 P,
        (Q : Ω → ℝ) =ᵐ[P]
          (fun ω => polymerLinearPartition n (polymerCoupling n τ β)
            (fun j => W (polymerCellLp n τ j) ω)) ∧
        Q = ∑ k ∈ Finset.range (polymerLength n), β ^ k • I k (g k) := by
  intro Ω _ P W hW I hI n τ β hτ
  -- The class built from the product indicators.
  set R : Lp ℝ 2 P := ∑ k ∈ Finset.range (polymerLength n), β ^ k •
    ∑ a : Fin k → ↥(polymerIndices n),
      polymerTupleCoeff n k τ a • I k (polymerCellProductLp n k τ (fun j => (a j).val)) with hR
  -- The noise on a normalized cell is the scaled noise on the cell, almost surely.
  have hG1 : ∀ᵐ ω ∂P, ∀ s : ℕ × ℤ, W (polymerCellLp n τ s) ω =
      (Real.sqrt (polymerCellVolume n τ))⁻¹ *
        W (indicatorConstLp 2 (measurableSet_polymerCell n τ s)
          (volume_polymerCell_ne_top n τ s) (1 : ℝ)) ω := by
    rw [ae_all_iff]
    intro s
    filter_upwards [hW.2.2.2.1 (Real.sqrt (polymerCellVolume n τ))⁻¹ 0
      (indicatorConstLp 2 (measurableSet_polymerCell n τ s) (volume_polymerCell_ne_top n τ s)
        (1 : ℝ))
      (indicatorConstLp 2 (measurableSet_polymerCell n τ s) (volume_polymerCell_ne_top n τ s)
        (1 : ℝ))] with ω hω
    rw [zero_smul, add_zero, zero_mul, add_zero] at hω
    exact hω
  -- On an admissible tuple the cells are disjoint, so the product clause applies.
  have hG2 : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (polymerLength n), ∀ a : Fin k → ↥(polymerIndices n),
      ((∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1)) →
      (I k (polymerCellProductLp n k τ (fun j => (a j).val)) : Ω → ℝ) ω =
        ∏ j, W (indicatorConstLp 2 (measurableSet_polymerCell n τ (a j).val)
          (volume_polymerCell_ne_top n τ (a j).val) (1 : ℝ)) ω := by
    rw [Filter.eventually_all_finset]
    intro k _
    rw [Filter.eventually_all]
    intro a
    by_cases hadm : (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1)
    · have hdisj : Pairwise (Function.onFun Disjoint (fun j => polymerCell n τ (a j).val)) := by
        intro j j' hjj'
        refine disjoint_polymerCell n τ hτ _ (a j).2 _ (a j').2 ?_
        intro heq
        exact hjj' (hadm.2.injective (congrArg Prod.fst heq))
      filter_upwards [hI k (fun j => polymerCell n τ (a j).val)
        (fun j => measurableSet_polymerCell n τ _) (fun j => volume_polymerCell_ne_top n τ _)
        (volume_pi_polymerCell_ne_top n k τ _) hdisj] with ω hω _
      exact hω
    · exact Filter.Eventually.of_forall (fun _ h => absurd h hadm)
  -- A representative of the class.
  have hG3 : (R : Ω → ℝ) =ᵐ[P] fun ω => ∑ k ∈ Finset.range (polymerLength n), β ^ k *
      ∑ a : Fin k → ↥(polymerIndices n), polymerTupleCoeff n k τ a *
        (I k (polymerCellProductLp n k τ (fun j => (a j).val)) : Ω → ℝ) ω := by
    have h2 : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (polymerLength n),
        ((∑ a : Fin k → ↥(polymerIndices n), polymerTupleCoeff n k τ a •
          I k (polymerCellProductLp n k τ (fun j => (a j).val)) : Lp ℝ 2 P) : Ω → ℝ) ω =
        ∑ a : Fin k → ↥(polymerIndices n), polymerTupleCoeff n k τ a *
          (I k (polymerCellProductLp n k τ (fun j => (a j).val)) : Ω → ℝ) ω := by
      rw [Filter.eventually_all_finset]
      intro k _
      exact coeFn_sum_smul _ _ _
    filter_upwards [coeFn_sum_smul (Finset.range (polymerLength n)) (fun k => β ^ k)
      (fun k => ∑ a : Fin k → ↥(polymerIndices n), polymerTupleCoeff n k τ a •
        I k (polymerCellProductLp n k τ (fun j => (a j).val))), h2] with ω h1 h2
    rw [hR, h1]
    exact Finset.sum_congr rfl (fun k hk => by rw [h2 k hk])
  -- The class represents the linear partition function.
  have hF : (R : Ω → ℝ) =ᵐ[P] fun ω => polymerLinearPartition n (polymerCoupling n τ β)
      (fun j => W (polymerCellLp n τ j) ω) := by
    filter_upwards [hG1, hG2, hG3] with ω h1 h2 h3
    rw [h3, polymerLinearPartition_eq_sum_tuples]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    unfold polymerTupleCoeff
    by_cases hadm : (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1)
    · rw [ite_eq_left hadm, ite_eq_left hadm, h2 k hk a hadm]
      simp_rw [h1]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc β ^ k * (walkVisitProbability (polymerLength n) k (fun j => (a j).val.1)
              (fun j => (a j).val.2) / (2 * Real.sqrt (polymerMesh n τ)) ^ k *
            ∏ j, W (indicatorConstLp 2 (measurableSet_polymerCell n τ (a j).val)
              (volume_polymerCell_ne_top n τ (a j).val) (1 : ℝ)) ω)
          = (β / (2 * Real.sqrt (polymerMesh n τ))) ^ k *
              (walkVisitProbability (polymerLength n) k (fun j => (a j).val.1)
                (fun j => (a j).val.2) *
              ∏ j, W (indicatorConstLp 2 (measurableSet_polymerCell n τ (a j).val)
                (volume_polymerCell_ne_top n τ (a j).val) (1 : ℝ)) ω) := by
            rw [div_pow]; ring
        _ = _ := by rw [← polymerCoupling_mul_inv_sqrt n τ β hτ]; ring
    · rw [ite_eq_right hadm, ite_eq_right hadm, zero_mul, mul_zero, mul_zero]
  refine ⟨(Lp.memLp R).ae_eq hF, fun g hg =>
    ⟨∑ k ∈ Finset.range (polymerLength n), β ^ k • I k (g k), ?_, rfl⟩⟩
  -- Each supplied class is the finite combination of the product indicators.
  have hgk : ∀ k ∈ Finset.range (polymerLength n), g k = ∑ a : Fin k → ↥(polymerIndices n),
      polymerTupleCoeff n k τ a • polymerCellProductLp n k τ (fun j => (a j).val) := by
    intro k hk
    apply Lp.ext
    refine (hg k (Finset.mem_range.1 hk)).trans ?_
    rw [polymerKernel_eq_sum]
    have h2 : ∀ᵐ q ∂(volume : Measure (Fin k → ℝ × ℝ)), ∀ a : Fin k → ↥(polymerIndices n),
        (polymerCellProductLp n k τ (fun j => (a j).val) : (Fin k → ℝ × ℝ) → ℝ) q =
          (Set.univ.pi (fun j => polymerCell n τ (a j).val)).indicator
            (fun _ => (1 : ℝ)) q := by
      rw [Filter.eventually_all]
      intro a
      exact indicatorConstLp_coeFn
    filter_upwards [coeFn_sum_smul Finset.univ (polymerTupleCoeff n k τ)
      (fun a => polymerCellProductLp n k τ (fun j => (a j).val)), h2] with q h1 h2
    rw [h1]
    exact Finset.sum_congr rfl (fun a _ => by rw [h2 a])
  have hQR : ∑ k ∈ Finset.range (polymerLength n), β ^ k • I k (g k) = R := by
    rw [hR]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [hgk k hk, map_sum]
    simp_rw [map_smul]
  rw [hQR]
  exact hF

end GreensCDRP

end
