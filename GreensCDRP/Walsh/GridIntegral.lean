module

public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import GreensCDRP.Walsh.Defs

/-!
# W13: the Walsh integral and the `M, p` norm of a grid form

Interface of helper item W13 (Run 035 plan, revision 2.1, §4.2, row W13). Let
`X = ∑_{j,l} c_{j,l} 1_{(τ_j, τ_{j+1}] × A_l}` almost everywhere on `Ω × ℝ²`, for a strictly
increasing time grid `τ_0 < ⋯ < τ_N` and spatial sets `A_l` (the grid form of W12b).

* **The integral.** If `τ_0 ≥ s`, the cells are Borel of finite measure, and each `c_{j,l}` is a
  `G_{τ_j}`-measurable random variable in `L²(ℙ)`, then every Walsh integral `J` (frozen
  `IsWalshIntegral`) gives `J(X) = ∑_{j,l} c_{j,l} W(1_{(τ_j, τ_{j+1}] × A_l})` almost surely.
* **The norm.** If the `A_l` are pairwise disjoint and the cells are Borel, then
  `‖X‖²_{M,p} = ∑_{j,l} ‖c_{j,l}‖²_{L^p(ℙ)} |(τ_j, τ_{j+1}] × A_l|` for every exponent `p`
  (`walshMNormSq`, D0).

Their consumer is W14, the moment inequality for elementary sums.
-/

public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- W13, the integral of a grid form: if
`X = ∑_{j,l} c_{j,l} 1_{(τ_j, τ_{j+1}] × A_l}` almost everywhere, with `s ≤ τ_0 < ⋯ < τ_N`, Borel
cells of finite measure and `G_{τ_j}`-measurable `c_{j,l} ∈ L²(ℙ)`, then every Walsh integral `J`
satisfies `J(X) = ∑_{j,l} c_{j,l} W(1_{(τ_j, τ_{j+1}] × A_l})` almost surely. -/
theorem walshIntegral_ae_eq_sum_of_ae_eq_grid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W s G J) (X : walshDomain P s G) (N : ℕ) (τ : Fin (N + 1) → ℝ)
    (hτ : ∀ j, s ≤ τ j) (hτm : StrictMono τ) (L : ℕ) (A : Fin L → Set ℝ)
    (hR : ∀ (j : Fin N) (l : Fin L), MeasurableSet (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l))
    (hRf : ∀ (j : Fin N) (l : Fin L),
      (volume : Measure (ℝ × ℝ)) (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l) ≠ ∞)
    (c : Fin N → Fin L → Ω → ℝ)
    (hc : ∀ (j : Fin N) (l : Fin L), Measurable[G (τ j.castSucc) (hτ j.castSucc)] (c j l))
    (hc2 : ∀ (j : Fin N) (l : Fin L), MemLp (c j l) 2 P)
    (hX : ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
      =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] fun z =>
        ∑ j, ∑ l, c j l z.1 *
          (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l).indicator (fun _ => (1 : ℝ)) z.2) :
    (J X : Ω → ℝ) =ᵐ[P] fun ω =>
      ∑ j, ∑ l, c j l ω * W (indicatorConstLp 2 (hR j l) (hRf j l) (1 : ℝ)) ω := by
  let E : Fin N → Fin L → walshDomain P s G := fun j l =>
    ⟨(memLp_two_mul_indicator P (c j l) (hc2 j l) _ (hR j l) (hRf j l)).toLp _,
      toLp_mem_walshDomain P s G (τ j.castSucc) (τ j.succ) (hτ j.castSucc) (A l) (c j l)
        (hR j l) (hRf j l) (hτm Fin.castSucc_lt_succ) (hc j l) (hc2 j l)⟩
  have hE : ∀ j l, ((E j l : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
      =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] fun z =>
        c j l z.1 * (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l).indicator (fun _ => (1 : ℝ)) z.2 :=
    fun j l => MemLp.coeFn_toLp (memLp_two_mul_indicator P (c j l) (hc2 j l) _ (hR j l) (hRf j l))
  have hXE : X = ∑ j, ∑ l, E j l := by
    refine Subtype.ext (Lp.ext ?_)
    simp only [Submodule.coe_sum]
    filter_upwards [hX, Lp.coeFn_fun_finsetSum Finset.univ fun j =>
        ∑ l, ((E j l : walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))),
      ae_all_iff.2 fun j => Lp.coeFn_fun_finsetSum Finset.univ fun l =>
        ((E j l : walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))),
      ae_all_iff.2 fun j => ae_all_iff.2 fun l => hE j l] with z hz hsum hsum' hEz
    rw [hz, hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsum' j]
    exact Finset.sum_congr rfl fun l _ => (hEz j l).symm
  have hJE : ∀ j l, (J (E j l) : Ω → ℝ) =ᵐ[P] fun ω =>
      c j l ω * W (indicatorConstLp 2 (hR j l) (hRf j l) (1 : ℝ)) ω := fun j l =>
    hJ (E j l) (τ j.castSucc) (τ j.succ) (hτ j.castSucc) (A l) (c j l) (hR j l) (hRf j l)
      (hτm Fin.castSucc_lt_succ) (hc j l) (hc2 j l) (hE j l)
  rw [hXE, map_sum]
  simp only [map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun j => ∑ l, J (E j l),
    ae_all_iff.2 fun j => Lp.coeFn_fun_finsetSum Finset.univ fun l => J (E j l),
    ae_all_iff.2 fun j => ae_all_iff.2 fun l => hJE j l] with ω hsum hsum' hJω
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsum' j]
  exact Finset.sum_congr rfl fun l _ => hJω j l

/-- Two cells of a strictly increasing grid that share a time lie in the same time step. -/
private lemma eq_of_mem_Ioc_grid {N : ℕ} (τ : Fin (N + 1) → ℝ) (hτm : StrictMono τ)
    {j j' : Fin N} {r : ℝ} (h : r ∈ Set.Ioc (τ j.castSucc) (τ j.succ))
    (h' : r ∈ Set.Ioc (τ j'.castSucc) (τ j'.succ)) : j = j' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : j.succ ≤ j'.castSucc := by change j.val + 1 ≤ j'.val; omega
    exact (not_lt_of_ge (h.2.trans (hτm.monotone hle))) h'.1
  · have hle : j'.succ ≤ j.castSucc := by change j'.val + 1 ≤ j.val; omega
    exact (not_lt_of_ge (h'.2.trans (hτm.monotone hle))) h.1

/-- W13, the `M, p` norm of a grid form: if
`X = ∑_{j,l} c_{j,l} 1_{(τ_j, τ_{j+1}] × A_l}` almost everywhere, with `τ` strictly increasing,
the `A_l` pairwise disjoint and the cells Borel, then
`‖X‖²_{M,p} = ∑_{j,l} ‖c_{j,l}‖²_{L^p(ℙ)} |(τ_j, τ_{j+1}] × A_l|`. -/
theorem walshMNormSq_eq_sum_of_ae_eq_grid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] (p : ℝ≥0∞) (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) (N : ℕ)
    (τ : Fin (N + 1) → ℝ) (hτm : StrictMono τ) (L : ℕ) (A : Fin L → Set ℝ)
    (hA : Pairwise (Function.onFun Disjoint A))
    (hR : ∀ (j : Fin N) (l : Fin L), MeasurableSet (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l))
    (c : Fin N → Fin L → Ω → ℝ)
    (hX : (X : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] fun z =>
      ∑ j, ∑ l, c j l z.1 *
        (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l).indicator (fun _ => (1 : ℝ)) z.2) :
    walshMNormSq P p X = ∑ j, ∑ l, eLpNorm (c j l) p P ^ 2 *
      (volume : Measure (ℝ × ℝ)) (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l) := by
  classical
  have huniq : ∀ (q : ℝ × ℝ) (j j' : Fin N) (l l' : Fin L),
      q ∈ Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l →
      q ∈ Set.Ioc (τ j'.castSucc) (τ j'.succ) ×ˢ A l' → j = j' ∧ l = l' := by
    intro q j j' l l' h h'
    refine ⟨eq_of_mem_Ioc_grid τ hτm h.1 h'.1, ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (hA hne) h.2 h'.2
  have hpt : ∀ q : ℝ × ℝ,
      eLpNorm (fun ω => ∑ j, ∑ l, c j l ω *
        (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l).indicator (fun _ => (1 : ℝ)) q) p P ^ 2 =
      ∑ j, ∑ l, (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l).indicator
        (fun _ => eLpNorm (c j l) p P ^ 2) q := by
    intro q
    by_cases hq : ∃ (j : Fin N) (l : Fin L), q ∈ Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l
    · obtain ⟨j₀, l₀, hq₀⟩ := hq
      have hsec : (fun ω => ∑ j, ∑ l, c j l ω *
          (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l).indicator (fun _ => (1 : ℝ)) q) =
          c j₀ l₀ := by
        funext ω
        rw [Finset.sum_eq_single j₀, Finset.sum_eq_single l₀, Set.indicator_of_mem hq₀, mul_one]
        · intro l _ hl
          rw [Set.indicator_of_notMem (fun h => hl (huniq q j₀ j₀ l l₀ h hq₀).2), mul_zero]
        · intro h
          exact absurd (Finset.mem_univ l₀) h
        · intro j _ hj
          refine Finset.sum_eq_zero fun l _ => ?_
          rw [Set.indicator_of_notMem (fun h => hj (huniq q j j₀ l l₀ h hq₀).1), mul_zero]
        · intro h
          exact absurd (Finset.mem_univ j₀) h
      rw [hsec, Finset.sum_eq_single j₀, Finset.sum_eq_single l₀, Set.indicator_of_mem hq₀]
      · intro l _ hl
        exact Set.indicator_of_notMem (fun h => hl (huniq q j₀ j₀ l l₀ h hq₀).2) _
      · intro h
        exact absurd (Finset.mem_univ l₀) h
      · intro j _ hj
        refine Finset.sum_eq_zero fun l _ => ?_
        exact Set.indicator_of_notMem (fun h => hj (huniq q j j₀ l l₀ h hq₀).1) _
      · intro h
        exact absurd (Finset.mem_univ j₀) h
    · have hq' : ∀ (j : Fin N) (l : Fin L), q ∉ Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l :=
        fun j l h => hq ⟨j, l, h⟩
      have hsec : (fun ω => ∑ j, ∑ l, c j l ω *
          (Set.Ioc (τ j.castSucc) (τ j.succ) ×ˢ A l).indicator (fun _ => (1 : ℝ)) q) = 0 := by
        funext ω
        simp [Set.indicator_of_notMem (hq' _ _)]
      rw [hsec]
      simp [Set.indicator_of_notMem (hq' _ _)]
  rw [walshMNormSq_congr_ae P p X _ hX]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun j _ =>
    Finset.measurable_sum _ fun l _ => measurable_const.indicator (hR j l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_finsetSum _ fun l _ => measurable_const.indicator (hR j l)]
  exact Finset.sum_congr rfl fun l _ => lintegral_indicator_const (hR j l) _

end GreensCDRP

end
