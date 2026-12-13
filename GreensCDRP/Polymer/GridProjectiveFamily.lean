module

public import GreensCDRP.Polymer.GridProjection
public import GreensCDRP.Frozen.Polymer.P2PFiniteDimLaw
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Tactic

/-! Finite-set marginals for the CDRP construction in `prop:polyexist(i)`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

private theorem projectiveFamily_of_fullGrid
    {s t : ℝ} (h : s < t)
    (M : ∀ {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)), StrictMono τ →
      Measure (Fin (k + 2) → ℝ))
    (hprob : ∀ {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ),
      IsProbabilityMeasure (M τ hτ))
    (hproj : ∀ {m k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
      (ι : Fin (m + 2) ↪o Fin (k + 2)),
      ι 0 = 0 → ι (Fin.last (m + 1)) = Fin.last (k + 1) →
      (M τ hτ).map (fun q => q ∘ ι) = M (τ ∘ ι) (hτ.comp ι.strictMono)) :
    ∃ L : ∀ F : Finset ↥(Icc s t), Measure (F → ℝ),
      (∀ F, IsProbabilityMeasure (L F)) ∧
      IsProjectiveMeasureFamily (α := fun _ : ↥(Icc s t) => ℝ) L ∧
      ∀ {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ),
        τ 0 = ⟨s, le_rfl, h.le⟩ → τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩ →
        let F := Finset.univ.image τ
        (L F).map (fun q i => q ⟨τ i, Finset.mem_image.mpr
          ⟨i, Finset.mem_univ i, rfl⟩⟩) = M τ hτ := by
  classical
  let l : ↥(Icc s t) := ⟨s, le_rfl, h.le⟩
  let r : ↥(Icc s t) := ⟨t, h.le, le_rfl⟩
  let S (F : Finset ↥(Icc s t)) := insert l (insert r F)
  have hcard (F : Finset ↥(Icc s t)) : 2 ≤ (S F).card := by
    apply Finset.Nontrivial.two_le_card
    exact ⟨l, by simp [S], r, by simp [S], fun heq => h.ne (congrArg Subtype.val heq)⟩
  let n (F : Finset ↥(Icc s t)) := (S F).card - 2
  let e (F : Finset ↥(Icc s t)) : Fin (n F + 2) ≃o S F :=
    (S F).orderIsoOfFin (by dsimp [n]; have := hcard F; omega)
  let τ (F : Finset ↥(Icc s t)) (i : Fin (n F + 2)) : ↥(Icc s t) := e F i
  have hτ (F : Finset ↥(Icc s t)) : StrictMono (τ F) :=
    (Subtype.strictMono_coe _).comp (e F).strictMono
  -- Sorting the padded set puts the two endpoints first and last.
  have hleft (F : Finset ↥(Icc s t)) : τ F 0 = l := by
    apply le_antisymm
    · have he := (e F).monotone (Fin.zero_le ((e F).symm ⟨l, by simp [S]⟩))
      have he' := (Subtype.strictMono_coe _).monotone he
      simpa only [OrderIso.apply_symm_apply] using he'
    · exact (τ F 0).property.1
  have hright (F : Finset ↥(Icc s t)) : τ F (Fin.last (n F + 1)) = r := by
    apply le_antisymm
    · exact (τ F _).property.2
    · have he := (e F).monotone (Fin.le_last ((e F).symm ⟨r, by simp [S]⟩))
      have he' := (Subtype.strictMono_coe _).monotone he
      simpa only [OrderIso.apply_symm_apply] using he'
  let idx (F : Finset ↥(Icc s t)) (u : F) : Fin (n F + 2) :=
    (e F).symm ⟨u, by simp only [S, Finset.mem_insert]; exact Or.inr (Or.inr u.property)⟩
  have hidx (F : Finset ↥(Icc s t)) (u : F) : τ F (idx F u) = u.val :=
    congrArg Subtype.val ((e F).apply_symm_apply _)
  let restrict (F : Finset ↥(Icc s t)) (q : Fin (n F + 2) → ℝ) (u : F) := q (idx F u)
  let L (F : Finset ↥(Icc s t)) := (M (τ F) (hτ F)).map (restrict F)
  have hrestrict (F : Finset ↥(Icc s t)) : Measurable (restrict F) :=
    .of_eval (fun u => measurable_pi_apply (idx F u))
  -- Inclusion of padded time sets gives the endpoint-preserving subgrid map.
  have hsub (F G : Finset ↥(Icc s t)) (hFG : F ⊆ G) : S F ⊆ S G :=
    Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hFG)
  have hMcongr {k : ℕ} (σ ρ : Fin (k + 2) → ↥(Icc s t))
      (hσ : StrictMono σ) (hρ : StrictMono ρ) (heq : σ = ρ) : M σ hσ = M ρ hρ := by
    subst ρ
    rfl
  have hmap {m : ℕ} (F : Finset ↥(Icc s t))
      (σ : Fin (m + 2) → ↥(Icc s t)) (hσ : StrictMono σ)
      (hmem : ∀ i, σ i ∈ S F) (hl : σ 0 = l) (hr : σ (Fin.last (m + 1)) = r) :
      ∃ ι : Fin (m + 2) ↪o Fin (n F + 2),
        ι 0 = 0 ∧ ι (Fin.last (m + 1)) = Fin.last (n F + 1) ∧ τ F ∘ ι = σ := by
    let f (i : Fin (m + 2)) : S F := ⟨σ i, hmem i⟩
    have hf : StrictMono f := hσ
    let ι : Fin (m + 2) ↪o Fin (n F + 2) :=
      (OrderEmbedding.ofStrictMono f hf).trans (e F).symm.toOrderEmbedding
    have heq : τ F ∘ ι = σ := by
      funext i
      exact congrArg Subtype.val ((e F).apply_symm_apply (f i))
    refine ⟨ι, ?_, ?_, heq⟩
    · apply (hτ F).injective
      exact (congrFun heq 0).trans (hl.trans (hleft F).symm)
    · apply (hτ F).injective
      exact (congrFun heq _).trans (hr.trans (hright F).symm)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro F
    have := hprob (τ F) (hτ F)
    exact inferInstance
  · intro G F hFG
    obtain ⟨ι, hi0, hilast, heq⟩ := hmap G (τ F) (hτ F)
      (fun i => hsub F G hFG (e F i).property) (hleft F) (hright F)
    have hgrid : (M (τ G) (hτ G)).map (fun q => q ∘ ι) = M (τ F) (hτ F) := by
      exact (hproj (τ G) (hτ G) ι hi0 hilast).trans (hMcongr _ _ _ _ heq)
    have hcomp : restrict F ∘ (fun q => q ∘ ι) =
        Finset.restrict₂ (π := fun _ => ℝ) hFG ∘ restrict G := by
      funext q u
      change q (ι (idx F u)) = q (idx G ⟨u, hFG u.property⟩)
      congr 1
      apply (hτ G).injective
      rw [show τ G (ι (idx F u)) = τ F (idx F u) from congrFun heq _]
      exact (hidx F u).trans (hidx G ⟨u, hFG u.property⟩).symm
    have hrestrict₂ : Measurable (Finset.restrict₂ (π := fun _ => ℝ) hFG) :=
      Finset.measurable_restrict₂ hFG
    change (M (τ F) (hτ F)).map (restrict F) =
      ((M (τ G) (hτ G)).map (restrict G)).map
        (Finset.restrict₂ (π := fun _ => ℝ) hFG)
    rw [← hgrid, Measure.map_map (hrestrict F) (.of_eval
      (fun i => measurable_pi_apply (ι i))), hcomp,
      Measure.map_map hrestrict₂ (hrestrict G)]
  · intro k σ hσ hl hr
    let F := Finset.univ.image σ
    obtain ⟨ι, hi0, hilast, heq⟩ := hmap F σ hσ (fun i =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))) hl hr
    have hgrid : (M (τ F) (hτ F)).map (fun q => q ∘ ι) = M σ hσ := by
      exact (hproj (τ F) (hτ F) ι hi0 hilast).trans (hMcongr _ _ _ _ heq)
    change ((M (τ F) (hτ F)).map (restrict F)).map _ = M σ hσ
    rw [Measure.map_map (.of_eval (fun i =>
      measurable_pi_apply ⟨σ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩))
      (hrestrict F)]
    convert hgrid using 1
    congr 1
    funext q i
    change q (idx F ⟨σ i, _⟩) = q (ι i)
    congr 1
    apply (hτ F).injective
    exact (hidx F _).trans (congrFun heq i).symm

/-- The padded grids extend to a projective family on all finite time sets,
as used for existence in `prop:polyexist`. -/
theorem exists_p2p_projectiveFamily : ∀ (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s < t) (hp : (∀ (s y t x : ℝ) (h : s < t), 0 < normalizedGreen z β s y t x h.le)), (∀ (s y r t x : ℝ) (hsr : s < r) (hrt : r < t), let g := fun a => greenFunction z β r a t x hrt * greenFunction z β s y r a hsr; Integrable g volume ∧ greenFunction z β s y t x (hsr.trans hrt) = ∫ a, g a) →
    ∃ L : ∀ F : Finset ↥(Icc s t), Measure (F → ℝ),
      (∀ F, IsProbabilityMeasure (L F)) ∧ IsProjectiveMeasureFamily (α := fun _ : ↥(Icc s t) => ℝ) L ∧
      ∀ {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ),
        τ 0 = ⟨s, le_rfl, h.le⟩ → τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩ →
        let F := Finset.univ.image τ
        (L F).map (fun q i => q ⟨τ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) =
          (p2pFiniteDimLaw z β y x (Subtype.val ∘ τ) ((Subtype.strictMono_coe _).comp hτ) (hp _ _ _ _ (((Subtype.strictMono_coe _).comp hτ) (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega))) (fun w i => hp _ _ _ _ (((Subtype.strictMono_coe _).comp hτ) Fin.castSucc_lt_succ))).map (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)) := by
  intro z β s y t x h hp hck
  let M {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ) :=
    (p2pFiniteDimLaw z β y x (Subtype.val ∘ τ) ((Subtype.strictMono_coe _).comp hτ)
      (hp _ _ _ _ (((Subtype.strictMono_coe _).comp hτ)
        (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega)))
      (fun w i => hp _ _ _ _ (((Subtype.strictMono_coe _).comp hτ)
        Fin.castSucc_lt_succ))).map
      (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ))
  -- Each sorted grid has mass one; padding preserves this probability law.
  have hprob {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ) :
      IsProbabilityMeasure (M τ hτ) := by
    have := (GreensCDRP.fullGrid_map_subgrid (m := 0) z β y x hp hck
      (Subtype.val ∘ τ) ((Subtype.strictMono_coe _).comp hτ)).1
    dsimp [M]
    infer_instance
  -- Its projection identity applies after coercing interval times to reals.
  have hproj {m k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
      (ι : Fin (m + 2) ↪o Fin (k + 2)) (hi0 : ι 0 = 0)
      (hilast : ι (Fin.last (m + 1)) = Fin.last (k + 1)) :
      (M τ hτ).map (fun q => q ∘ ι) = M (τ ∘ ι) (hτ.comp ι.strictMono) := by
    exact (GreensCDRP.fullGrid_map_subgrid z β y x hp hck
      (Subtype.val ∘ τ) ((Subtype.strictMono_coe _).comp hτ)).2 ι hi0 hilast
  exact projectiveFamily_of_fullGrid h M hprob hproj

end GreensCDRP
