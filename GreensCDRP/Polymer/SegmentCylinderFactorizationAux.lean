module

public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import Mathlib.MeasureTheory.Integral.Marginal
public import GreensCDRP.Polymer.IntervalGrid
public import GreensCDRP.Polymer.EndpointGridMarginal
public import GreensCDRP.Analysis.HeatMeasurable

/-! Grid-local marginal identities for the cylinder calculation in `prop:polyexist(iii)`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- In `prop:polyexist(iii)`, the segment and outside observation times fit on
one sorted grid with the two segment endpoints inserted. Their coordinate maps
retain repetitions and distinguish the middle from the outside coordinates. -/
theorem exists_sorted_segment_grid
    (s u v t : ℝ) (hsu : s < u) (huv : u < v) (hvt : v < t)
    {n m : ℕ} (τF : Fin n → ↥(Icc u v)) (τE : Fin m → ↥(Icc s t))
    (hout : ∀ a, (τE a).1 ≤ u ∨ v ≤ (τE a).1) :
    ∃ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)), StrictMono τ ∧
      τ 0 = ⟨s, le_rfl, (hsu.trans (huv.trans hvt)).le⟩ ∧
      τ (Fin.last (k + 1)) = ⟨t, (hsu.trans (huv.trans hvt)).le, le_rfl⟩ ∧
      ∃ (i j : Fin (k + 2)) (ιF : Fin n → Fin (k + 2)) (ιE : Fin m → Fin (k + 2)),
        0 < i ∧ i < j ∧ j < Fin.last (k + 1) ∧
        (τ i).1 = u ∧ (τ j).1 = v ∧
        (∀ a, (τ (ιF a)).1 = (τF a).1 ∧ i ≤ ιF a ∧ ιF a ≤ j) ∧
        (∀ a, τ (ιE a) = τE a ∧ (ιE a ≤ i ∨ j ≤ ιE a)) := by
  classical
  let U : ↥(Icc s t) := ⟨u, hsu.le, (huv.trans hvt).le⟩
  let V : ↥(Icc s t) := ⟨v, (hsu.trans huv).le, hvt.le⟩
  let τF' : Fin n → ↥(Icc s t) := fun a =>
    ⟨(τF a).1, hsu.le.trans (τF a).2.1, (τF a).2.2.trans hvt.le⟩
  let S := insert U (insert V ((Finset.univ.image τF') ∪ (Finset.univ.image τE)))
  obtain ⟨k, τ, hτ, hleft, hright, hcover⟩ :=
    exists_sorted_path_grid s t (hsu.trans (huv.trans hvt)) S
  obtain ⟨i, hi⟩ := hcover U (Finset.mem_insert_self _ _)
  obtain ⟨j, hj⟩ := hcover V (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hF (a : Fin n) : ∃ b, τ b = τF' a := hcover _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))))
  have hE (a : Fin m) : ∃ b, τ b = τE a := hcover _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))))
  choose ιF hιF using hF
  choose ιE hιE using hE
  refine ⟨k, τ, hτ, hleft, hright, i, j, ιF, ιE, ?_, ?_, ?_,
    congrArg Subtype.val hi, congrArg Subtype.val hj, ?_, ?_⟩
  -- Strict ordering places u and v strictly inside the ambient grid.
  · apply hτ.lt_iff_lt.mp
    apply Subtype.coe_lt_coe.mp
    simpa only [hleft, hi] using hsu
  · apply hτ.lt_iff_lt.mp
    apply Subtype.coe_lt_coe.mp
    simpa only [hi, hj] using huv
  · apply hτ.lt_iff_lt.mp
    apply Subtype.coe_lt_coe.mp
    simpa only [hj, hright] using hvt
  -- Every segment observation belongs to the closed middle block.
  · intro a
    refine ⟨congrArg Subtype.val (hιF a), ?_, ?_⟩
    · apply hτ.le_iff_le.mp
      apply Subtype.coe_le_coe.mp
      simpa only [hi, hιF] using (τF a).2.1
    · apply hτ.le_iff_le.mp
      apply Subtype.coe_le_coe.mp
      simpa only [hj, hιF] using (τF a).2.2
  -- Every outside observation belongs to one of the two closed outside blocks.
  · intro a
    refine ⟨hιE a, ?_⟩
    rcases hout a with ha | ha
    · apply Or.inl
      apply hτ.le_iff_le.mp
      apply Subtype.coe_le_coe.mp
      simpa only [hιE, hi] using ha
    · apply Or.inr
      apply hτ.le_iff_le.mp
      apply Subtype.coe_le_coe.mp
      simpa only [hιE, hj] using ha

/-- The middle Green factor inserted in `prop:polyexist(iii)` (L20) cancels
between the outside density and the normalized segment density. -/
theorem p2p_grid_density_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (g : ι → ℝ) (den middle : ℝ)
    (hg : ∀ i, 0 ≤ g i) (hden : 0 < den) (hmiddle : 0 < middle) :
    ENNReal.ofReal ((∏ i, g i) / den) =
      ENNReal.ofReal (((∏ i ∈ Sᶜ, g i) * middle) / den) *
        ENNReal.ofReal ((∏ i ∈ S, g i) / middle) := by
  -- Split the adjacent factors into the segment and its complement.
  have hprod : (∏ i, g i) = (∏ i ∈ Sᶜ, g i) * ∏ i ∈ S, g i := by
    rw [← Finset.prod_mul_prod_compl S g, mul_comm]
  have hout : 0 ≤ ((∏ i ∈ Sᶜ, g i) * middle) / den :=
    div_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => hg i) hmiddle.le) hden.le
  -- Positivity makes the division a genuine cancellation.
  rw [← ENNReal.ofReal_mul hout, hprod]
  congr 1
  field_simp [hden.ne', hmiddle.ne']

/-- In `prop:polyexist(iii)`, the product of factors outside the segment is
unchanged when only the strictly interior coordinates of the segment change. -/
theorem outside_grid_product_congr {k : ℕ}
    (i j : Fin (k + 2)) (K : Fin (k + 1) → ℝ → ℝ → ℝ)
    (q q' : Fin (k + 2) → ℝ)
    (hq : ∀ r, r ≤ i ∨ j ≤ r → q r = q' r) :
    (∏ e ∈ (Finset.univ.filter
      (fun e : Fin (k + 1) => i ≤ e.castSucc ∧ e.castSucc < j))ᶜ,
      K e (q e.castSucc) (q e.succ)) =
    ∏ e ∈ (Finset.univ.filter
      (fun e : Fin (k + 1) => i ≤ e.castSucc ∧ e.castSucc < j))ᶜ,
      K e (q' e.castSucc) (q' e.succ) := by
  classical
  -- Each outside edge has both of its endpoints in the closed outside blocks.
  apply Finset.prod_congr rfl
  intro e he
  have he' : ¬(i ≤ e.castSucc ∧ e.castSucc < j) := by
    simpa only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] using he
  have hstart : e.castSucc ≤ i ∨ j ≤ e.castSucc := by
    simp only [Fin.le_def, Fin.lt_def,
      Fin.val_castSucc] at he' ⊢
    omega
  have hend : e.succ ≤ i ∨ j ≤ e.succ := by
    simp only [Fin.le_def, Fin.lt_def,
      Fin.val_castSucc, Fin.val_succ] at he' ⊢
    omega
  rw [hq _ hstart, hq _ hend]

/-- In `eq:p2pdef`, the segment tuple is its strictly interior coordinates
with its two boundary coordinates adjoined. -/
theorem segment_grid_pad_eq {k m : ℕ} (i : ℕ) (hi : i + m + 1 < k + 2)
    (q : Fin (k + 2) → ℝ) :
    (Fin.cons (q ⟨i, by omega⟩)
      (Fin.snoc (fun a : Fin m => q ⟨i + a.1 + 1, by omega⟩)
        (q ⟨i + m + 1, hi⟩)) : Fin (m + 2) → ℝ) =
      fun a => q ⟨i + a.1, by omega⟩ := by
  -- Separate the left endpoint, right endpoint, and strictly interior entries.
  funext a
  refine Fin.cases ?_ (fun b => ?_) a
  · simp only [Fin.cons_zero, Fin.val_zero, Nat.add_zero]
  · refine Fin.lastCases ?_ (fun b => ?_) b
    · simp only [Fin.cons_succ, Fin.snoc_last, Fin.val_succ, Fin.val_last]
      exact congrArg q ((Fin.mk_eq_mk).2 (Nat.add_assoc i m 1))
    · simp only [Fin.cons_succ, Fin.snoc_castSucc, Fin.val_succ, Fin.val_castSucc]
      exact congrArg q ((Fin.mk_eq_mk).2 (Nat.add_assoc i b.1 1))

/-- The consecutive middle factors in `prop:polyexist(iii)` can be indexed
by the segment edges, preserving both endpoint coordinates. -/
theorem segment_grid_product_reindex {k m : ℕ} (i : ℕ) (hi : i + m + 1 < k + 2)
    (K : Fin (k + 1) → ℝ → ℝ → ℝ) (q : Fin (k + 2) → ℝ) :
    let shift : Fin (m + 2) → Fin (k + 2) := fun a => ⟨i + a.1, by omega⟩
    let edge : Fin (m + 1) → Fin (k + 1) := fun a => ⟨i + a.1, by omega⟩
    (∏ e ∈ Finset.univ.image edge, K e (q e.castSucc) (q e.succ)) =
      ∏ a : Fin (m + 1), K (edge a) (q (shift a.castSucc)) (q (shift a.succ)) := by
  classical
  dsimp only
  -- Translation gives a bijection onto the finite set of middle edges.
  rw [Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro a _
    rfl
  · intro a _ b _ hab
    apply Fin.ext
    have hval := congrArg Fin.val hab
    dsimp only at hval
    omega

/-- In `prop:polyexist(iii)`, integrating only the middle coordinates can be
reindexed by the segment coordinates after the outside coordinates are fixed. -/
theorem lmarginal_grid_fiber {k m : ℕ} (e : Fin m → Fin k) (he : Function.Injective e)
    (w : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ≥0∞) (g : (Fin m → ℝ) → ℝ≥0∞)
    (hg : Measurable g)
    (hfiber : ∀ w' : Fin k → ℝ,
      (∀ r ∉ Finset.univ.image e, w' r = w r) → f w' = g (w' ∘ e)) :
    lmarginal (fun _ : Fin k => (volume : Measure ℝ)) (Finset.univ.image e) f w =
      ∫⁻ b : Fin m → ℝ, g b := by
  -- Replacing middle coordinates leaves the outside coordinates fixed.
  have hreplace :
      lmarginal (fun _ : Fin k => (volume : Measure ℝ)) (Finset.univ.image e) f w =
      lmarginal (fun _ : Fin k => (volume : Measure ℝ)) (Finset.univ.image e)
        (fun w' => g (w' ∘ e)) w := by
    unfold lmarginal
    apply lintegral_congr
    intro b
    apply hfiber
    intro r hr
    simp only [Function.updateFinset, hr, dite_false]
  -- Mathlib's marginal reindexing supplies the change of product coordinates.
  simpa only [lmarginal_univ, Function.dcomp_def, ← volume_pi] using
    hreplace.trans (lmarginal_image he Finset.univ hg w)

/-- Positive normalized Green values give positive Green factors in
`eq:p2pdef`, including the factor inserted in L20. -/
theorem segment_green_pos (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s < t)
    (hz : 0 < normalizedGreen z β s y t x h.le) :
    0 < greenFunction z β s y t x h := by
  have hheat : 0 < heat (t - s) (x - y) := by
    unfold heat
    rw [Set.indicator_of_mem (show t - s ∈ Ioi 0 from sub_pos.mpr h), mul_one]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.2
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr h)))) (Real.exp_pos _)
  exact mul_pos hheat hz

/-- The fixed-time Green factors in the cylinder calculation of
`prop:polyexist(iii)` are measurable in both spatial levels. -/
theorem measurable_segment_green {α : Type*} [MeasurableSpace α]
    (z : NormalizedGreenFunction) (β s t : ℝ) (h : s < t)
    (a b : α → ℝ) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun w => greenFunction z β s (a w) t (b w) h) := by
  have htuple : Measurable (fun w => (s, a w, t, b w)) :=
    measurable_const.prodMk (ha.prodMk (measurable_const.prodMk hb))
  have hz : Measurable (fun w => z (⟨(s, a w, t, b w), h.le⟩, β)) :=
    z.continuous.measurable.comp
      ((htuple.subtype_mk (p := fun p => p ∈ timeOrderedQuadruples) (h := fun _ => h.le)).prodMk
        (measurable_const : Measurable (fun _ : α => β)))
  exact (measurable_heat.comp (measurable_const.prodMk (hb.sub ha))).mul hz

/-- Reindexing the time and space arguments preserves the Green factors in
the cylinder calculation of `prop:polyexist(iii)`. -/
theorem segment_green_congr (z : NormalizedGreenFunction) (β : ℝ)
    {s y t x s' y' t' x' : ℝ} {h : s < t} {h' : s' < t'}
    (hs : s = s') (hy : y = y') (ht : t = t') (hx : x = x') :
    greenFunction z β s y t x h = greenFunction z β s' y' t' x' h' := by
  subst s'; subst y'; subst t'; subst x'
  rfl

/-- Testing the full-grid marginal in `eq:p2pdef` is integration against
the actual product of Green factors, using only local positivity witnesses. -/
theorem p2p_grid_lintegral_local
    (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s < t)
    (Q : PathLaw s t) (hQ : IsP2PPolymer z β s y t x h Q)
    (hpins : Q.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧
      Q.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1)
    {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
    (hl : τ 0 = ⟨s, le_rfl, h.le⟩) (hr : τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩)
    (H : (Fin (k + 2) → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ X, H (pathGrid τ X) ∂Q.toMeasure) =
      ∫⁻ w : Fin k → ℝ,
        ENNReal.ofReal ((∏ r : Fin (k + 1), greenFunction z β (τ r.castSucc).1
          ((Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) r.castSucc) (τ r.succ).1
          ((Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) r.succ)
          (hτ Fin.castSucc_lt_succ)) /
          greenFunction z β (τ 0).1 y (τ (Fin.last (k + 1))).1 x
            (hτ (show (0 : Fin (k + 2)) < Fin.last (k + 1) by
              simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega))) *
          H (Fin.cons y (Fin.snoc w x)) := by
  obtain ⟨hd, hs, hfull⟩ := pathMarginal_eq_fullGrid_local z β s y t x h Q hQ hpins τ hτ hl hr
  have hpad := measurable_segment_pad (k := k) y x
  have hgrid : Measurable (pathGrid τ) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  rw [← lintegral_map hH hgrid, show Q.toMeasure.map (pathGrid τ) = pathMarginal Q τ from rfl,
    hfull, lintegral_map hH hpad]
  unfold p2pFiniteDimLaw
  have hm : Measurable (fun w : Fin k → ℝ =>
      ENNReal.ofReal ((∏ r : Fin (k + 1), greenFunction z β (τ r.castSucc).1
        ((Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) r.castSucc) (τ r.succ).1
        ((Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) r.succ)
        (hτ Fin.castSucc_lt_succ)) /
        greenFunction z β (τ 0).1 y (τ (Fin.last (k + 1))).1 x
          (hτ (show (0 : Fin (k + 2)) < Fin.last (k + 1) by
            simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega)))) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.div _ measurable_const
    exact Finset.measurable_prod _ (fun r _ => measurable_segment_green z β _ _ _ _ _
      ((measurable_pi_apply _).comp hpad) ((measurable_pi_apply _).comp hpad))
  simp only [greenFunction, normalizedGreen, Function.comp_apply] at hm ⊢
  exact lintegral_withDensity_eq_lintegral_mul volume hm (hH.comp hpad)

end GreensCDRP

end
