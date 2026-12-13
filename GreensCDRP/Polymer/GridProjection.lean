module

public import GreensCDRP.Polymer.GridProjectionAux
public import GreensCDRP.Polymer.GridDeletion

@[expose] public section

namespace GreensCDRP
open MeasureTheory

/-- On the endpoint-only grid in `eq:p2pdef`, the numerator equals the denominator,
so the law is the Lebesgue probability on the empty product. -/
theorem p2pFiniteDimLaw_empty (z : NormalizedGreenFunction) (β y x : ℝ)
    (τ : Fin 2 → ℝ) (hτ : StrictMono τ)
    (hp : ∀ (s y t x : ℝ) (h : s < t), 0 < normalizedGreen z β s y t x h.le) :
    p2pFiniteDimLaw z β y x τ hτ
      (hp _ _ _ _ (hτ (Fin.castSucc_lt_last 0)))
      (fun _w _i => hp _ _ _ _ (hτ Fin.castSucc_lt_succ)) = volume := by
  have h01 : (0 : Fin 1).succ = Fin.last 1 := by decide
  have htime : 0 < τ (Fin.last 1) - τ 0 := sub_pos.mpr (hτ (by decide))
  have hheat : 0 < heat (τ (Fin.last 1) - τ 0) (x - y) := by
    unfold heat
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr htime), mul_one]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have hden : heat (τ (Fin.last 1) - τ 0) (x - y) *
      z (⟨(τ 0, y, τ (Fin.last 1), x), hτ.monotone (Fin.zero_le _)⟩, β) ≠ 0 :=
    (mul_pos hheat (hp _ _ _ _ (hτ (by decide)))).ne'
  unfold p2pFiniteDimLaw
  have hdensity : (fun w : Fin 0 → ℝ =>
      ENNReal.ofReal ((∏ i : Fin 1,
        heat (τ i.succ - τ i.castSucc)
          ((Fin.cons y (Fin.snoc w x) : Fin 2 → ℝ) i.succ -
            (Fin.cons y (Fin.snoc w x) : Fin 2 → ℝ) i.castSucc) *
          z (⟨(τ i.castSucc, (Fin.cons y (Fin.snoc w x) : Fin 2 → ℝ) i.castSucc,
            τ i.succ, (Fin.cons y (Fin.snoc w x) : Fin 2 → ℝ) i.succ),
            (hτ Fin.castSucc_lt_succ).le⟩, β)) /
          (heat (τ (Fin.last 1) - τ 0) (x-y) *
            z (⟨(τ 0, y, τ (Fin.last 1), x), hτ.monotone (Fin.zero_le _)⟩, β)))) =
      fun _ => 1 := by
    funext w
    simpa only [Fin.prod_univ_one, h01, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.snoc_zero,
      ENNReal.ofReal_one] using congrArg ENNReal.ofReal (div_self hden)
  rw [hdensity]
  simpa only [Pi.one_def] using (withDensity_one (μ := (volume : Measure (Fin 0 → ℝ))))

/-- Every grid law in `eq:p2pdef` has mass one and projects to every
endpoint-preserving subgrid. -/
theorem fullGrid_map_subgrid : ∀ {m k : ℕ} (z : NormalizedGreenFunction) (β y x : ℝ) (hp : (∀ (s y t x : ℝ) (h : s < t), 0 < normalizedGreen z β s y t x h.le)), (∀ (s y r t x : ℝ) (hsr : s < r) (hrt : r < t), let g := fun a => greenFunction z β r a t x hrt * greenFunction z β s y r a hsr; Integrable g volume ∧ greenFunction z β s y t x (hsr.trans hrt) = ∫ a, g a) →
    ∀ (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ),
      IsProbabilityMeasure (p2pFiniteDimLaw z β y x τ hτ (hp _ _ _ _ (hτ (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega))) (fun w i => hp _ _ _ _ (hτ Fin.castSucc_lt_succ))) ∧
      ∀ (ι : Fin (m + 2) ↪o Fin (k + 2)), ι 0 = 0 → ι (Fin.last (m + 1)) = Fin.last (k + 1) →
      let hσ := hτ.comp ι.strictMono
      ((p2pFiniteDimLaw z β y x τ hτ (hp _ _ _ _ (hτ (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega))) (fun w i => hp _ _ _ _ (hτ Fin.castSucc_lt_succ))).map (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ))).map (fun q => q ∘ ι) =
        (p2pFiniteDimLaw z β y x (τ ∘ ι) hσ (hp _ _ _ _ (hσ (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega))) (fun w i => hp _ _ _ _ (hσ Fin.castSucc_lt_succ))).map (fun w : Fin m → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (m + 2) → ℝ)) := by
  intro m k z β y x hp hCK τ hτ
  let L : ∀ {n : ℕ} (σ : Fin (n + 2) → ℝ), StrictMono σ →
      Measure (Fin (n + 2) → ℝ) := fun {n} σ hσ =>
    (p2pFiniteDimLaw z β y x σ hσ
      (hp _ _ _ _ (hσ (Fin.castSucc_lt_last 0)))
      (fun w i => hp _ _ _ _ (hσ Fin.castSucc_lt_succ))).map
        (fun w : Fin n → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (n + 2) → ℝ))
  -- Iterate the Chapman–Kolmogorov deletion identity over missing points.
  have hdel : ∀ {n : ℕ} (σ : Fin (n + 3) → ℝ) (hσ : StrictMono σ)
      (δ : Fin (n + 2) ↪o Fin (n + 3)), δ 0 = 0 →
      δ (Fin.last (n + 1)) = Fin.last (n + 2) →
      (L σ hσ).map (fun q => q ∘ δ) = L (σ ∘ δ) (hσ.comp δ.strictMono) := by
    intro n σ hσ δ hd0 hdl
    exact fullGrid_map_delete z β y x hp hCK σ hσ δ hd0 hdl
  constructor
  · -- Project onto the endpoint-only grid, whose density is one.
    have hf : StrictMono (fun i : Fin 2 =>
        if i = 0 then (0 : Fin (k + 2)) else Fin.last (k + 1)) := by
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 1 := by omega
      rw [ha, hb]
      change (if (0 : Fin 2) = 0 then (0 : Fin (k + 2)) else Fin.last (k + 1)) <
        (if (1 : Fin 2) = 0 then (0 : Fin (k + 2)) else Fin.last (k + 1))
      rw [ite_eq_left (rfl : (0 : Fin 2) = 0),
        ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
      simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]
      omega
    let ε : Fin 2 ↪o Fin (k + 2) :=
      { toFun := fun i => if i = 0 then 0 else Fin.last (k + 1)
        inj' := hf.injective
        map_rel_iff' := hf.le_iff_le }
    have he0 : ε 0 = 0 := by
      change (if (0 : Fin 2) = 0 then (0 : Fin (k + 2)) else Fin.last (k + 1)) = 0
      rw [ite_eq_left rfl]
    have hel : ε (Fin.last 1) = Fin.last (k + 1) := by
      change (if (Fin.last 1 : Fin 2) = 0 then (0 : Fin (k + 2)) else Fin.last (k + 1)) = _
      rw [ite_eq_right (by decide)]
    have heq := fullGrid_projection_of_delete L hdel τ hτ ε he0 hel
    have hempty := p2pFiniteDimLaw_empty z β y x (τ ∘ ε) (hτ.comp ε.strictMono) hp
    have : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) := by
      rw [Measure.volume_pi_eq_dirac]
      infer_instance
    have : IsProbabilityMeasure (L (τ ∘ ε) (hτ.comp ε.strictMono)) := by
      dsimp [L]
      rw [hempty]
      infer_instance
    have : IsProbabilityMeasure ((L τ hτ).map (fun q => q ∘ ε)) := heq.symm ▸ inferInstance
    have hrestrict : Measurable (fun q : Fin (k + 2) → ℝ => q ∘ ε) :=
      Measurable.of_eval (fun i => measurable_pi_apply (ε i))
    have : IsProbabilityMeasure (L τ hτ) :=
      Measure.isProbabilityMeasure_of_map hrestrict.aemeasurable
    have hpad : Measurable (fun w : Fin k → ℝ =>
        (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)) := by
      apply Measurable.of_eval
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact measurable_const
      · refine Fin.lastCases ?_ (fun a => ?_) j
        · simpa only [Fin.cons_succ, Fin.snoc_last] using
            (measurable_const : Measurable (fun _ : Fin k → ℝ => x))
        · simpa only [Fin.cons_succ, Fin.snoc_castSucc] using (measurable_pi_apply a)
    exact Measure.isProbabilityMeasure_of_map hpad.aemeasurable
  · intro ι hi0 hil
    exact fullGrid_projection_of_delete L hdel τ hτ ι hi0 hil

end GreensCDRP
