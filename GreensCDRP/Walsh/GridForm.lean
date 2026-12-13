module

public import GreensCDRP.Frozen.Assumptions.WalshElementaryIntegrands
import GreensCDRP.Walsh.TimeGrid
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# W12b: spatial atoms and the grid form of elementary sums

Interface of helper item W12b (Run 035 plan, revision 2.1, §4.2, row W12b).

* **Spatial atoms.** Finitely many Borel sets `B_i ⊆ ℝ` of finite Lebesgue measure are, each, the
  disjoint union of some of finitely many pairwise disjoint Borel atoms `A_l` of finite measure:
  `1_{B_i} = ∑_{l ∈ S_i} 1_{A_l}`.
* **Grid form.** Let `G` be an increasing family of σ-algebras from time `s`. Every finite linear
  combination `X` of elementary integrands `Y 1_{(a,b] × B}` (`s ≤ a < b`, `B` Borel of finite
  measure, `Y` a `G_a`-measurable random variable in `L^q`) has a grid form: a strictly increasing
  time grid `τ_0 < τ_1 < ⋯ < τ_N` in `[s, ∞)`, pairwise disjoint Borel atoms `A_l` of finite
  measure, and `G_{τ_j}`-measurable coefficients `c_{j,l} ∈ L^q` with
  `X = ∑_{j,l} c_{j,l} 1_{(τ_j, τ_{j+1}] × A_l}` almost everywhere on `Ω × ℝ²`.

The grid comes from W12a (`exists_grid_indicator_Ioc_eq_sum`). The grid form is an existential
statement, not a definition (Run 035 formalizability review, §5 item 5). Its consumers are W13
and W14: the cells `(τ_j, τ_{j+1}] × A_l` are pairwise disjoint, and each summand is again an
elementary integrand.
-/

public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- Membership in the atom of the sign pattern `σ`. -/
private lemma mem_ite_iff (B : Set ℝ) (b : Bool) (z : ℝ) :
    z ∈ (if b = true then B else Bᶜ) ↔ (z ∈ B ↔ b = true) := by
  cases b <;> simp

/-- W12b, spatial atoms: finitely many Borel sets `B_i ⊆ ℝ` of finite measure are disjoint unions
of pairwise disjoint Borel atoms `A_l` of finite measure, `1_{B_i} = ∑_{l ∈ S_i} 1_{A_l}`. -/
theorem exists_atoms_indicator_eq_sum (n : ℕ) (B : Fin n → Set ℝ)
    (hB : ∀ i, MeasurableSet (B i)) (hBf : ∀ i, volume (B i) ≠ ∞) :
    ∃ (L : ℕ) (A : Fin L → Set ℝ) (S : Fin n → Finset (Fin L)),
      (∀ l, MeasurableSet (A l)) ∧ (∀ l, volume (A l) ≠ ∞) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      ∀ (i : Fin n) (z : ℝ), (B i).indicator (fun _ => (1 : ℝ)) z =
        ∑ l ∈ S i, (A l).indicator (fun _ => (1 : ℝ)) z := by
  classical
  let e := Fintype.equivFin (Fin n → Bool)
  let At : (Fin n → Bool) → Set ℝ := fun σ =>
    (⋃ i, B i) ∩ ⋂ i, (if σ i = true then B i else (B i)ᶜ)
  have hmem : ∀ σ z, z ∈ At σ ↔ (∃ i, z ∈ B i) ∧ ∀ i, (z ∈ B i ↔ σ i = true) := by
    intro σ z
    simp only [At, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, mem_ite_iff]
  have hunique : ∀ σ σ' z, z ∈ At σ → z ∈ At σ' → σ = σ' := by
    intro σ σ' z h h'
    funext i
    have h1 := ((hmem σ z).1 h).2 i
    have h2 := ((hmem σ' z).1 h').2 i
    cases hσ : σ i <;> cases hσ' : σ' i <;> simp_all
  refine ⟨Fintype.card (Fin n → Bool), fun l => At (e.symm l),
    fun i => Finset.univ.filter (fun l => e.symm l i = true), ?_, ?_, ?_, ?_⟩
  · intro l
    refine (MeasurableSet.iUnion hB).inter (MeasurableSet.iInter fun i => ?_)
    by_cases h : e.symm l i = true
    · simp only [h, ↓reduceIte]
      exact hB i
    · simp only [h]
      exact (hB i).compl
  · intro l
    refine ne_top_of_le_ne_top ?_ (measure_mono (μ := volume) Set.inter_subset_left)
    refine ne_top_of_le_ne_top ?_ (measure_iUnion_fintype_le volume B)
    exact ENNReal.sum_ne_top.2 fun i _ => hBf i
  · intro l l' hll'
    refine Set.disjoint_left.2 fun z hz hz' => hll' ?_
    exact e.symm.injective (hunique _ _ z hz hz')
  · intro i z
    by_cases hz : z ∈ B i
    · let σz : Fin n → Bool := fun k => decide (z ∈ B k)
      have hzσ : z ∈ At σz := (hmem σz z).2 ⟨⟨i, hz⟩, fun k => by simp [σz]⟩
      have hσi : σz i = true := by simp [σz, hz]
      rw [Set.indicator_of_mem hz, Finset.sum_eq_single (e σz)]
      · have h' : z ∈ At (e.symm (e σz)) := by rw [Equiv.symm_apply_apply]; exact hzσ
        exact (Set.indicator_of_mem h' (fun _ => (1 : ℝ))).symm
      · intro l _ hl
        refine Set.indicator_of_notMem (fun hzl => hl ?_) (fun _ => (1 : ℝ))
        rw [hunique _ _ z hzσ hzl, Equiv.apply_symm_apply]
      · intro hnot
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [Equiv.symm_apply_apply]; exact hσi⟩) hnot
    · rw [Set.indicator_of_notMem hz]
      refine (Finset.sum_eq_zero fun l hl => ?_).symm
      refine Set.indicator_of_notMem (fun hzl => hz ?_) _
      exact ((hmem _ z).1 hzl).2 i |>.2 (Finset.mem_filter.1 hl).2

/-- The indicator of a product cell, as a product of indicators. -/
private lemma indicator_prod_apply (I B : Set ℝ) (q : ℝ × ℝ) :
    (I ×ˢ B).indicator (fun _ => (1 : ℝ)) q =
      I.indicator (fun _ => (1 : ℝ)) q.1 * B.indicator (fun _ => (1 : ℝ)) q.2 :=
  Set.indicator_prod_one

/-- W12b, grid form: for a family `G` increasing from time `s`, every finite linear combination
`X` of elementary integrands with coefficients in `L^q` equals, almost everywhere on `Ω × ℝ²`,
`∑_{j,l} c_{j,l} 1_{(τ_j, τ_{j+1}] × A_l}` for a strictly increasing grid `τ` in `[s, ∞)`,
pairwise disjoint Borel atoms `A_l` of finite measure, and `G_{τ_j}`-measurable `c_{j,l} ∈ L^q`. -/
theorem exists_grid_form_of_mem_span {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    (hG : ∀ (t t' : ℝ) (ht : s ≤ t) (htt' : t ≤ t'), G t ht ≤ G t' (ht.trans htt'))
    (q : ℝ≥0∞) (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
    (hX : X ∈ Submodule.span ℝ (walshElementaryIntegrands P s G q)) :
    ∃ (N : ℕ) (τ : Fin (N + 1) → ℝ) (hτ : ∀ j, s ≤ τ j) (L : ℕ) (A : Fin L → Set ℝ)
      (c : Fin N → Fin L → Ω → ℝ),
      StrictMono τ ∧ (∀ l, MeasurableSet (A l)) ∧ (∀ l, volume (A l) ≠ ∞) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ j l, Measurable[G (τ j.castSucc) (hτ j.castSucc)] (c j l)) ∧
      (∀ j l, MemLp (c j l) q P) ∧
      (X : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] fun z =>
        ∑ j, ∑ l, c j l z.1 *
          (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l).indicator (fun _ => (1 : ℝ)) z.2 := by
  classical
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hX
  have hgen : ∀ i, ∃ (a b : ℝ) (has : s ≤ a) (B : Set ℝ) (Y : Ω → ℝ), a < b ∧
      MeasurableSet B ∧ volume B ≠ ∞ ∧ Measurable[G a has] Y ∧ MemLp Y q P ∧
      ((g i : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
          fun z => Y z.1 * (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) z.2 :=
    fun i => (g i).2
  choose a b has B Y hab hBm hBf hYG hYq hgY using hgen
  obtain ⟨N, τ, hτm, hτ0, -, -, -, hgrid⟩ :=
    exists_grid_indicator_Ioc_eq_sum s n a b has fun i => (has i).trans (hab i).le
  obtain ⟨L, A, S, hAm, hAf, hAd, hatoms⟩ := exists_atoms_indicator_eq_sum n B hBm hBf
  have hτs : ∀ j, s ≤ τ j := fun j => hτ0 ▸ hτm.monotone (Fin.zero_le j)
  let T : Fin N → Fin L → Finset (Fin n) := fun j l =>
    Finset.univ.filter fun i => (a i ≤ τ j.castSucc ∧ τ j.succ ≤ b i) ∧ l ∈ S i
  let c : Fin N → Fin L → Ω → ℝ := fun j l ω => ∑ i ∈ T j l, f i * Y i ω
  refine ⟨N, τ, hτs, L, A, c, hτm, hAm, hAf, hAd, ?_, ?_, ?_⟩
  · intro j l
    refine Finset.measurable_sum _ fun i hi => ?_
    have hle : a i ≤ τ j.castSucc := (Finset.mem_filter.1 hi).2.1.1
    exact ((hYG i).mono (hG (a i) (τ j.castSucc) (has i) hle) le_rfl).const_mul (f i)
  · intro j l
    exact memLp_finsetSum _ fun i _ => (hYq i).const_mul (f i)
  · have hX' : (X : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] fun z =>
        ∑ i, f i * (Y i z.1 * (Set.Ioc (a i) (b i) ×ˢ B i).indicator (fun _ => (1 : ℝ)) z.2) := by
      rw [← hfg]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i =>
          f i • ((g i : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))),
        ae_all_iff.2 fun i => Lp.coeFn_smul (f i)
          ((g i : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))),
        ae_all_iff.2 hgY] with z hsum hsmul hY
      rw [hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsmul i, Pi.smul_apply, hY i, smul_eq_mul]
    filter_upwards [hX'] with z hz
    rw [hz]
    -- Expand each generator over the grid and the atoms, and regroup by cells.
    have hexp : ∀ i, f i * (Y i z.1 *
        (Set.Ioc (a i) (b i) ×ˢ B i).indicator (fun _ => (1 : ℝ)) z.2) =
        ∑ j : Fin N, ∑ l : Fin L,
          (if (a i ≤ τ j.castSucc ∧ τ j.succ ≤ b i) ∧ l ∈ S i then f i * Y i z.1 else 0) *
          (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l).indicator (fun _ => (1 : ℝ)) z.2 := by
      intro i
      rw [indicator_prod_apply, hgrid i z.2.1, hatoms i z.2.2, Finset.sum_mul_sum,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_ite_mem_eq (S i), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [indicator_prod_apply]
      by_cases h1 : a i ≤ τ j.castSucc ∧ τ j.succ ≤ b i
      · by_cases h2 : l ∈ S i
        · simp only [h1, h2, and_self, ↓reduceIte]
          ring
        · simp [h2]
      · simp [h1]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    simp only [c, T]
    rw [Finset.sum_filter]

end GreensCDRP

end
