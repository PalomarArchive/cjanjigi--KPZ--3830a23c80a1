module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Last-coordinate transport for chaos kernels

Shared product-measure and box facts for `eq:SHEchaos` and the chaos-to-mild argument
in `thm:rnreg(vi)`. Sections always put the last coordinate before the prefix.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

/-- Appending the last time-space pair preserves product Lebesgue measure
(`eq:SHEchaos`). This includes the empty prefix. -/
theorem measurePreserving_snoc (k : ℕ) :
    MeasurePreserving (fun q : (Fin k → ℝ × ℝ) × (ℝ × ℝ) =>
        Fin.snoc (α := fun _ => ℝ × ℝ) q.1 q.2)
      ((volume : Measure (Fin k → ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ)))
      (volume : Measure (Fin (k + 1) → ℝ × ℝ)) := by
  -- Isolate the last coordinate, then swap it behind the prefix.
  have he := MeasurePreserving.symm _
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure (ℝ × ℝ)))
      (Fin.last k))
  have h := he.comp (Measure.measurePreserving_swap (μ := (volume : Measure (Fin k → ℝ × ℝ)))
    (ν := (volume : Measure (ℝ × ℝ))))
  have hf : (fun q : (Fin k → ℝ × ℝ) × (ℝ × ℝ) => Fin.snoc (α := fun _ => ℝ × ℝ) q.1 q.2) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ × ℝ) (Fin.last k)).symm ∘
        Prod.swap := by
    funext q
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_last]
    rfl
  rw [hf]
  exact h

/-- An a.e. property of a chaos kernel holds for a.e. last pair, then a.e. prefix
(`eq:SHEchaos`). -/
theorem ae_ae_snoc {k : ℕ} {Q : (Fin (k + 1) → ℝ × ℝ) → Prop}
    (h : ∀ᵐ p ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)), Q p) :
    ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), ∀ᵐ u ∂(volume : Measure (Fin k → ℝ × ℝ)),
      Q (Fin.snoc (α := fun _ => ℝ × ℝ) u y) := by
  -- Pull back along `snoc` and swap before taking the a.e. sections.
  have h1 := (measurePreserving_snoc k).quasiMeasurePreserving.ae h
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
    (ν := (volume : Measure (Fin k → ℝ × ℝ)))).quasiMeasurePreserving.ae h1
  exact Measure.ae_ae_of_ae_prod h2

/-- Equality of chaos kernels passes to a.e. last-coordinate section
(`eq:SHEchaos`). -/
theorem ae_snoc_section {k : ℕ} {f g : (Fin (k + 1) → ℝ × ℝ) → ℝ}
    (h : f =ᵐ[volume] g) :
    ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)),
      (fun u => f (Fin.snoc (α := fun _ => ℝ × ℝ) u y)) =ᵐ[volume]
        fun u => g (Fin.snoc (α := fun _ => ℝ × ℝ) u y) := by
  exact ae_ae_snoc h

/-- A product-box indicator splits into its prefix and last-cell indicators
(`eq:SHEchaos`), including empty boxes and the empty prefix. -/
theorem indicator_pi_snoc {k : ℕ} (R : Fin (k + 1) → Set (ℝ × ℝ))
    (u : Fin k → ℝ × ℝ) (y : ℝ × ℝ) :
    (Set.univ.pi R).indicator (fun _ => (1 : ℝ)) (Fin.snoc (α := fun _ => ℝ × ℝ) u y) =
      (Set.univ.pi fun i : Fin k => R i.castSucc).indicator (fun _ => (1 : ℝ)) u *
        (R (Fin.last k)).indicator (fun _ => (1 : ℝ)) y := by
  -- Membership splits into the prefix conditions and the last-cell condition.
  have hmem : Fin.snoc (α := fun _ => ℝ × ℝ) u y ∈ Set.univ.pi R ↔
      u ∈ (Set.univ.pi fun i : Fin k => R i.castSucc) ∧ y ∈ R (Fin.last k) := by
    simp only [Set.mem_univ_pi, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
  by_cases hu : u ∈ (Set.univ.pi fun i : Fin k => R i.castSucc) <;>
    by_cases hy : y ∈ R (Fin.last k) <;>
    simp [hmem, hu, hy]

/-- A nonempty half-open box inside the chronological region starts after `s`,
and each cell ends before any later cell starts (`eq:SHEchaos`, `thm:rnreg(vi)`).
Nonemptiness is explicit: containment alone gives no bounds for an empty box. -/
theorem chronological_box_bounds {k : ℕ} (s : ℝ) (a b : Fin (k + 1) → ℝ × ℝ)
    (hne : ∀ i, (a i).1 < (b i).1 ∧ (a i).2 < (b i).2)
    (hsub : (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) ⊆
      {p | s < (p 0).1 ∧ StrictMono fun i => (p i).1}) :
    s ≤ (a 0).1 ∧ ∀ i j : Fin (k + 1), i < j → (b i).1 ≤ (a j).1 := by
  -- Vary one time coordinate of the upper corner within its cell.
  have hupd : ∀ (j : Fin (k + 1)) (c : ℝ), (a j).1 < c → c ≤ (b j).1 →
      s < (Function.update b j (c, (b j).2) 0).1 ∧
        StrictMono fun i => (Function.update b j (c, (b j).2) i).1 := by
    intro j c hc1 hc2
    apply hsub
    rw [Set.mem_univ_pi]
    intro i
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      exact ⟨⟨hc1, hc2⟩, ⟨(hne i).2, le_rfl⟩⟩
    · rw [Function.update_of_ne hij]
      exact ⟨⟨(hne i).1, le_rfl⟩, ⟨(hne i).2, le_rfl⟩⟩
  -- Chronology separates the time intervals of distinct cells.
  have hle : ∀ i j : Fin (k + 1), i < j → (b i).1 ≤ (a j).1 := by
    intro i j hij
    by_contra hlt
    push Not at hlt
    have h := (hupd j (min (b i).1 (b j).1) (lt_min hlt (hne j).1) (min_le_right _ _)).2 hij
    simp only [Function.update_of_ne hij.ne, Function.update_self] at h
    exact lt_irrefl _ (h.trans_le (min_le_left _ _))
  -- Varying the first time coordinate gives the lower endpoint bound.
  have hs0 : s ≤ (a 0).1 := by
    by_contra hlt
    push Not at hlt
    have h := (hupd 0 (min s (b 0).1) (lt_min hlt (hne 0).1) (min_le_right _ _)).1
    rw [Function.update_self] at h
    have h' : s < min s (b 0).1 := h
    exact lt_irrefl _ (h'.trans_le (min_le_left _ _))
  exact ⟨hs0, hle⟩

end GreensCDRP

end
