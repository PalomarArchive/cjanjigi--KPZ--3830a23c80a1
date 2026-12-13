module

public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Tactic

/-!
# Finite-grid adapters for CDRP existence

These adapters implement the padding and marginal-reading steps in `prop:polyexist(i)`.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

private theorem exists_padded_time_grid {s t : ℝ} (h : s < t)
    (F : Finset ↥(Icc s t)) :
    ∃ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)) (_hτ : StrictMono τ),
      τ 0 = ⟨s, le_rfl, h.le⟩ ∧
      τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩ ∧
      F ⊆ Finset.univ.image τ := by
  classical
  let l : ↥(Icc s t) := ⟨s, le_rfl, h.le⟩
  let r : ↥(Icc s t) := ⟨t, h.le, le_rfl⟩
  let G := insert l (insert r F)
  have hlr : l ≠ r := fun he => h.ne (congrArg Subtype.val he)
  have htwo : 2 ≤ G.card := by
    have hsub : ({l, r} : Finset _) ⊆ G := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [G]
    simpa only [Finset.card_pair hlr] using Finset.card_le_card hsub
  let k := G.card - 2
  have hcard : G.card = k + 2 := by dsimp [k]; omega
  let e := G.orderIsoOfFin hcard
  let τ : Fin (k + 2) → ↥(Icc s t) := fun i => (e i).1
  have hτ : StrictMono τ := (Subtype.strictMono_coe _).comp e.strictMono
  have hrange : ∀ a ∈ G, ∃ i, τ i = a := by
    intro a ha
    exact ⟨e.symm ⟨a, ha⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  obtain ⟨i, hi⟩ := hrange l (by simp [G])
  obtain ⟨j, hj⟩ := hrange r (by simp [G])
  refine ⟨k, τ, hτ, ?_, ?_, ?_⟩
  · apply le_antisymm
    · change τ 0 ≤ l
      rw [← hi]
      exact hτ.monotone (Fin.zero_le i)
    · exact (τ 0).2.1
  · apply le_antisymm
    · exact (τ (Fin.last (k + 1))).2.2
    · change r ≤ τ (Fin.last (k + 1))
      rw [← hj]
      exact hτ.monotone (Fin.le_last j)
  · intro a ha
    obtain ⟨i, hi⟩ := hrange a (by simp [G, ha])
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩

private theorem lintegral_pair_from_grid {s t : ℝ}
    (L : ∀ F : Finset ↥(Icc s t), Measure (F → ℝ))
    (hL : IsProjectiveMeasureFamily (α := fun _ : ↥(Icc s t) => ℝ) L)
    {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t))
    (u v : ↥(Icc s t)) (i j : Fin (k + 2)) (hi : τ i = u) (hj : τ j = v)
    (M : Measure (Fin (k + 2) → ℝ))
    (hM : (L (Finset.univ.image τ)).map
      (fun q a => q ⟨τ a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩) = M)
    (ν : ℝ) :
    (∫⁻ q, ENNReal.ofReal (dist (q ⟨u, by simp⟩) (q ⟨v, by simp⟩) ^ ν)
      ∂(L ({u, v} : Finset ↥(Icc s t)))) =
      ∫⁻ q, ENNReal.ofReal (dist (q i) (q j) ^ ν) ∂M := by
  classical
  let G := Finset.univ.image τ
  have hsub : ({u, v} : Finset ↥(Icc s t)) ⊆ G := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  rw [hL G {u, v} hsub, lintegral_map (g := Finset.restrict₂ hsub) (by fun_prop)
    (measurable_pi_iff.mpr (fun a => measurable_pi_apply (⟨a.1, hsub a.2⟩ : G)))]
  rw [← hM, lintegral_map (by fun_prop) (by fun_prop)]
  apply lintegral_congr
  intro q
  apply congrArg ENNReal.ofReal
  apply congrArg (fun d : ℝ => d ^ ν)
  apply congrArg₂ dist
  · exact congrArg q (Subtype.ext hi.symm)
  · exact congrArg q (Subtype.ext hj.symm)

/-- The padded finite law gives the same two-coordinate moment as its projective family,
as used in `prop:polyexist(i)` and `eq:Q2pt`. -/
theorem p2p_projective_pair_moment_le {s t : ℝ} (h : s < t)
    (z : NormalizedGreenFunction) (β y x : ℝ)
    (hp : ∀ (s y t x : ℝ) (h : s < t), 0 < normalizedGreen z β s y t x h.le)
    (L : ∀ F : Finset ↥(Icc s t), Measure (F → ℝ))
    (hL : IsProjectiveMeasureFamily (α := fun _ : ↥(Icc s t) => ℝ) L)
    (hgrid : ∀ {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ),
      τ 0 = ⟨s, le_rfl, h.le⟩ → τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩ →
      let F := Finset.univ.image τ
      (L F).map (fun q i => q ⟨τ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) =
        (p2pFiniteDimLaw z β y x (Subtype.val ∘ τ) ((Subtype.strictMono_coe _).comp hτ)
          (hp _ _ _ _ (((Subtype.strictMono_coe _).comp hτ) (by
            simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega)))
          (fun w i => hp _ _ _ _ (((Subtype.strictMono_coe _).comp hτ)
            Fin.castSucc_lt_succ))).map
          (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)))
    (γ C : ℝ) (hγ : 0 < γ)
    (hmoment : ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ),
      τ 0 = s → τ (Fin.last (k + 1)) = t →
      ∃ hden hstep, ∀ (i j : Fin (k + 2)), i < j →
        let Q := p2pFiniteDimLaw z β y x τ hτ hden hstep
        let moment := fun w : Fin k → ℝ =>
          |(Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) j -
            (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i| ^ γ
        Integrable moment Q ∧ (∫ w, moment w ∂Q) ≤ C * |τ j - τ i| ^ (γ / 2)) :
    ∀ u v : ↥(Icc s t),
      (∫⁻ q, ENNReal.ofReal (dist (q ⟨u, by simp⟩) (q ⟨v, by simp⟩) ^ γ)
        ∂(L ({u, v} : Finset ↥(Icc s t)))) ≤
        ENNReal.ofReal (C * dist u v ^ (γ / 2)) := by
  classical
  intro u v
  by_cases huv : u = v
  · subst v
    simp only [dist_self, Real.zero_rpow hγ.ne', ENNReal.ofReal_zero,
      lintegral_zero, zero_le]
  -- Pad the two observations by the interval endpoints and sort.
  obtain ⟨k, τ, hτ, hl, hr, hsub⟩ := exists_padded_time_grid h {u, v}
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hsub (by simp : u ∈ ({u, v} : Finset _)))
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (hsub (by simp : v ∈ ({u, v} : Finset _)))
  have hij : i ≠ j := fun he => huv (hi.symm.trans ((congrArg τ he).trans hj))
  let σ := Subtype.val ∘ τ
  have hσ : StrictMono σ := (Subtype.strictMono_coe _).comp hτ
  obtain ⟨hden, hstep, hbound⟩ := hmoment k σ hσ
    (congrArg Subtype.val hl) (congrArg Subtype.val hr)
  have hbound' :
      let Q := p2pFiniteDimLaw z β y x σ hσ hden hstep
      let moment := fun w : Fin k → ℝ =>
        |(Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) j -
          (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i| ^ γ
      Integrable moment Q ∧ (∫ w, moment w ∂Q) ≤ C * |σ j - σ i| ^ (γ / 2) := by
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact hbound i j hij
    · simpa only [abs_sub_comm] using hbound j i hji
  obtain ⟨hint, hbound'⟩ := hbound'
  -- Read the pair through the full grid, then use its integrable moment.
  rw [lintegral_pair_from_grid L hL τ u v i j hi hj _ (hgrid τ hτ hl hr)]
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  have hdist : ∀ a b : ℝ, dist a b = |b - a| := by
    intro a b
    rw [dist_comm, Real.dist_eq]
  simp only [hdist]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun w => Real.rpow_nonneg (abs_nonneg _) _))]
  apply ENNReal.ofReal_le_ofReal
  have htime : |σ j - σ i| = dist u v := by
    change |(τ j).1 - (τ i).1| = dist u v
    rw [hi, hj, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  rwa [htime] at hbound'

/-- A continuous realization of the padded grids has the interior marginals in
`eq:p2pdef`, as required in `prop:polyexist(i)`. -/
theorem isP2PPolymer_of_projective_marginals {s t : ℝ} (h : s < t)
    (z : NormalizedGreenFunction) (β y x : ℝ)
    (hp : ∀ (s y t x : ℝ) (h : s < t), 0 < normalizedGreen z β s y t x h.le)
    (L : ∀ F : Finset ↥(Icc s t), Measure (F → ℝ))
    (hgrid : ∀ {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ),
      τ 0 = ⟨s, le_rfl, h.le⟩ → τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩ →
      let F := Finset.univ.image τ
      (L F).map (fun q i => q ⟨τ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) =
        (p2pFiniteDimLaw z β y x (Subtype.val ∘ τ) ((Subtype.strictMono_coe _).comp hτ)
          (hp _ _ _ _ (((Subtype.strictMono_coe _).comp hτ) (by
            simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega)))
          (fun w i => hp _ _ _ _ (((Subtype.strictMono_coe _).comp hτ)
            Fin.castSucc_lt_succ))).map
          (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)))
    (Q : PathLaw s t)
    (hQ : ∀ F : Finset ↥(Icc s t), Q.toMeasure.map (fun f (u : F) => f u) = L F) :
    IsP2PPolymer z β s y t x h Q := by
  intro k τ hτ hl hr
  have hl' : τ 0 = ⟨s, le_rfl, h.le⟩ := Subtype.ext hl
  have hr' : τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩ := Subtype.ext hr
  let F := Finset.univ.image τ
  have heval : Measurable (fun f : Path s t => fun u : F => f u.1) :=
    measurable_pi_iff.mpr (fun u => ContinuousMap.measurable_eval u.1)
  have henum : Measurable (fun q : F → ℝ => fun i : Fin (k + 2) =>
      q ⟨τ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) := by fun_prop
  have hfull := hgrid τ hτ hl' hr'
  dsimp only at hfull
  rw [← hQ F, Measure.map_map henum heval] at hfull
  have hinter := congrArg
    (fun M : Measure (Fin (k + 2) → ℝ) =>
      M.map (fun q (i : Fin k) => q i.succ.castSucc)) hfull
  rw [Measure.map_map (by fun_prop) (henum.comp heval),
    Measure.map_map (by fun_prop) (by fun_prop)] at hinter
  refine ⟨hp _ _ _ _ (((Subtype.strictMono_coe _).comp hτ) (by
    simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega)),
    fun w i => hp _ _ _ _ (((Subtype.strictMono_coe _).comp hτ) Fin.castSucc_lt_succ), ?_⟩
  have hpad : ((fun q : Fin (k + 2) → ℝ => fun i : Fin k => q i.succ.castSucc) ∘
      (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ))) = id := by
    funext w i
    simp only [Function.comp_apply, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc,
      id_eq]
  rw [hpad, Measure.map_id] at hinter
  exact hinter

end GreensCDRP

end
