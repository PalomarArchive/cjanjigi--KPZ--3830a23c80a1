module

public import GreensCDRP.Frozen.Polymer.P2PFiniteDimLaw
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Preorder.Finite

@[expose] public section

namespace GreensCDRP
open MeasureTheory

/-- Iterating deletion gives every endpoint-preserving projection in `eq:p2pdef`.
The family here includes the pinned endpoints. -/
theorem fullGrid_projection_of_delete
    (L : ∀ {k : ℕ} (τ : Fin (k + 2) → ℝ), StrictMono τ → Measure (Fin (k + 2) → ℝ))
    (hdelete : ∀ {k : ℕ} (τ : Fin (k + 3) → ℝ) (hτ : StrictMono τ)
      (ι : Fin (k + 2) ↪o Fin (k + 3)), ι 0 = 0 →
      ι (Fin.last (k + 1)) = Fin.last (k + 2) →
      (L τ hτ).map (fun q => q ∘ ι) = L (τ ∘ ι) (hτ.comp ι.strictMono)) :
    ∀ {m k : ℕ} (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ)
      (ι : Fin (m + 2) ↪o Fin (k + 2)), ι 0 = 0 →
      ι (Fin.last (m + 1)) = Fin.last (k + 1) →
      (L τ hτ).map (fun q => q ∘ ι) = L (τ ∘ ι) (hτ.comp ι.strictMono) := by
  classical
  intro m k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro τ hτ ι hzero hlast
    have hmk : m ≤ k := by
      have := Fintype.card_le_of_injective ι ι.injective
      simp only [Fintype.card_fin] at this
      omega
    by_cases heq : m = k
    · subst m
      -- A strictly increasing self-embedding of a finite chain is the identity.
      have hi : ∀ i, ι i = i := by
        intro i
        exact ι.strictMono.apply_eq
      have hι : (fun q : Fin (k + 2) → ℝ => q ∘ ι) = id := by
        funext q i
        simp only [Function.comp_apply, hi, id_eq]
      have ht : τ ∘ ι = τ := by funext i; simp only [Function.comp_apply, hi]
      rw [hι, Measure.map_id]
      simp only [ht]
    · -- Choose a missing interior point and factor the subgrid through its deletion.
      have hns : ¬ Function.Surjective ι := by
        intro hs
        have := Fintype.card_le_of_surjective ι hs
        simp only [Fintype.card_fin] at this
        omega
      obtain ⟨p, hp⟩ : ∃ p, ∀ i, ι i ≠ p := by
        simpa only [Function.Surjective, not_forall, not_exists] using hns
      have hpzero : p ≠ 0 := by intro hp0; exact hp 0 (hzero.trans hp0.symm)
      have hplast : p ≠ Fin.last (k + 1) := by
        intro hpl
        exact hp (Fin.last (m + 1)) (hlast.trans hpl.symm)
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      let δ : Fin (n + 2) ↪o Fin (n + 3) := Fin.succAboveOrderEmb p
      have hd0 : δ 0 = 0 := Fin.succAbove_ne_zero_zero hpzero
      have hdl : δ (Fin.last (n + 1)) = Fin.last (n + 2) :=
        Fin.succAbove_ne_last_last hplast
      let j : Fin (m + 2) ↪o Fin (n + 2) :=
        { toFun := fun i => (finSuccAboveOrderIso p).symm ⟨ι i, hp i⟩
          inj' := by
            intro a b hab
            apply ι.injective
            have := congrArg (fun v => ((finSuccAboveOrderIso p) v).val) hab
            simpa only [OrderIso.apply_symm_apply] using this
          map_rel_iff' := by
            intro a b
            exact (finSuccAboveOrderIso p).symm.le_iff_le.trans ι.le_iff_le }
      have hj : ∀ i, δ (j i) = ι i := by
        intro i
        exact congrArg Subtype.val ((finSuccAboveOrderIso p).apply_symm_apply ⟨ι i, hp i⟩)
      have hj0 : j 0 = 0 := δ.injective ((hj 0).trans (hzero.trans hd0.symm))
      have hjl : j (Fin.last (m + 1)) = Fin.last (n + 1) :=
        δ.injective ((hj _).trans (hlast.trans hdl.symm))
      have hfirst := hdelete τ hτ δ hd0 hdl
      have hsecond := ih n (by omega) (τ ∘ δ) (hτ.comp δ.strictMono) j hj0 hjl
      have hmap : Measurable (fun q : Fin (n + 2) → ℝ => q ∘ j) :=
        Measurable.of_eval (fun i => measurable_pi_apply (j i))
      have hdmap : Measurable (fun q : Fin (n + 3) → ℝ => q ∘ δ) :=
        Measurable.of_eval (fun i => measurable_pi_apply (δ i))
      rw [← hfirst, Measure.map_map hmap hdmap] at hsecond
      have hc : (fun q : Fin (n + 3) → ℝ => (q ∘ δ) ∘ j) =
          (fun q => q ∘ ι) := by
        funext q i
        exact congrArg q (hj i)
      have ht : (τ ∘ δ) ∘ j = τ ∘ ι := by
        funext i
        exact congrArg τ (hj i)
      change (L τ hτ).map (fun q => (q ∘ δ) ∘ j) = _ at hsecond
      rw [hc] at hsecond
      simpa only [ht] using hsecond

end GreensCDRP
