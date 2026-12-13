module

public import GreensCDRP.Polymer.GridDeletionAux

/-! Deletion of one interior coordinate in the finite-grid law `eq:p2pdef`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

private theorem grid_green_pos (z : NormalizedGreenFunction) (β : ℝ)
    (hp : ∀ (s y t x : ℝ) (h : s < t), 0 < normalizedGreen z β s y t x h.le)
    (s y t x : ℝ) (h : s < t) : 0 < greenFunction z β s y t x h := by
  have hheat : 0 < heat (t - s) (x - y) := by
    rw [heat, indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr h)), mul_one]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr h)))) (Real.exp_pos _)
  exact mul_pos hheat (hp s y t x h)

private theorem grid_law_eq {k : ℕ} (z : NormalizedGreenFunction) (β y x : ℝ)
    (hp : ∀ (s y t x : ℝ) (h : s < t), 0 < normalizedGreen z β s y t x h.le)
    (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) :
    p2pFiniteDimLaw z β y x τ hτ
      (hp _ _ _ _ (hτ Fin.last_pos))
      (fun _w i => hp _ _ _ _ (hτ (Fin.castSucc_lt_succ (i := i)))) =
    (volume : Measure (Fin k → ℝ)).withDensity (fun w =>
      (∏ i : Fin (k + 1), ENNReal.ofReal (greenFunction z β
        (τ i.castSucc) ((Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i.castSucc)
        (τ i.succ) ((Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i.succ) (hτ Fin.castSucc_lt_succ))) /
      ENNReal.ofReal (greenFunction z β (τ 0) y (τ (Fin.last (k + 1))) x
        (hτ Fin.last_pos))) := by
  unfold p2pFiniteDimLaw
  congr 1
  funext w
  let q : Fin (k + 2) → ℝ := Fin.cons y (Fin.snoc w x)
  change ENNReal.ofReal ((∏ i : Fin (k + 1),
    greenFunction z β (τ i.castSucc) (q i.castSucc) (τ i.succ) (q i.succ)
      (hτ Fin.castSucc_lt_succ)) /
    greenFunction z β (τ 0) y (τ (Fin.last (k + 1))) x (hτ Fin.last_pos)) = _
  rw [ENNReal.ofReal_div_of_pos (grid_green_pos z β hp _ _ _ _ _),
    ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      (grid_green_pos z β hp _ _ _ _ (hτ (Fin.castSucc_lt_succ (i := i)))).le)]

private theorem grid_density_measurable {k : ℕ} (z : NormalizedGreenFunction) (β y x : ℝ)
    (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) :
    Measurable (fun w : Fin k → ℝ =>
      (∏ i : Fin (k + 1), ENNReal.ofReal (greenFunction z β
        (τ i.castSucc) ((Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i.castSucc)
        (τ i.succ) ((Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i.succ) (hτ Fin.castSucc_lt_succ))) /
      ENNReal.ofReal (greenFunction z β (τ 0) y (τ (Fin.last (k + 1))) x
        (hτ Fin.last_pos))) := by
  refine Measurable.div (Finset.measurable_prod _ (fun i _ => ?_)) measurable_const
  exact (continuous_grid_green z β _ _ _ _ _
    ((continuous_apply _).comp (continuous_grid_pad y x))
    ((continuous_apply _).comp (continuous_grid_pad y x))).measurable.ennreal_ofReal

private theorem grid_map_removeNth {k : ℕ} (z : NormalizedGreenFunction) (β y x : ℝ)
    (hp : ∀ (s y t x : ℝ) (h : s < t), 0 < normalizedGreen z β s y t x h.le)
    (hCK : ∀ (s y r t x : ℝ) (hsr : s < r) (hrt : r < t),
      let g := fun a => greenFunction z β r a t x hrt * greenFunction z β s y r a hsr
      Integrable g volume ∧ greenFunction z β s y t x (hsr.trans hrt) = ∫ a, g a)
    (τ : Fin (k + 3) → ℝ) (hτ : StrictMono τ) (p : Fin (k + 1)) :
    let σ := τ ∘ (p.castSucc.succ).succAbove
    let hσ := hτ.comp (Fin.strictMono_succAbove (p.castSucc.succ))
    (p2pFiniteDimLaw z β y x τ hτ
      (hp _ _ _ _ (hτ Fin.last_pos))
      (fun _w i => hp _ _ _ _ (hτ (Fin.castSucc_lt_succ (i := i))))).map p.removeNth =
    p2pFiniteDimLaw z β y x σ hσ
      (hp _ _ _ _ (hσ Fin.last_pos))
      (fun _w i => hp _ _ _ _ (hσ (Fin.castSucc_lt_succ (i := i)))) := by
  classical
  intro σ hσ
  let r := p.castSucc.succ
  have hsr : p.castSucc.castSucc < r := Fin.castSucc_lt_succ (i := p.castSucc)
  have hrt : r < p.succ.succ := by
    simpa only [r, Fin.succ_castSucc] using (Fin.castSucc_lt_succ (i := p.succ))
  let D := ENNReal.ofReal (greenFunction z β (τ 0) y (τ (Fin.last (k + 2))) x
    (hτ Fin.last_pos))
  have hσ0 : σ 0 = τ 0 := by simp only [σ, Function.comp_apply, Fin.succ_succAbove_zero]
  have hσlast : σ (Fin.last (k + 1)) = τ (Fin.last (k + 2)) := by
    simp only [σ, Function.comp_apply,
      Fin.succAbove_ne_last_last ((Fin.succ_ne_last_iff p.castSucc).mpr (Fin.castSucc_ne_last p))]
  -- Write the two densities as products of nonnegative edge factors.
  rw [grid_law_eq z β y x hp τ hτ, grid_law_eq z β y x hp σ hσ]
  apply grid_map_withDensity_removeNth p _ _ (grid_density_measurable z β y x τ hτ)
  intro w
  let q : Fin (k + 2) → ℝ := Fin.cons y (Fin.snoc w x)
  let v (a : ℝ) : Fin (k + 3) → ℝ := Fin.cons y (Fin.snoc (p.insertNth a w) x)
  let F (a : ℝ) (i : Fin (k + 2)) := ENNReal.ofReal
    (greenFunction z β (τ i.castSucc) (v a i.castSucc) (τ i.succ) (v a i.succ)
      (hτ Fin.castSucc_lt_succ))
  let H (j : Fin (k + 1)) := ENNReal.ofReal
    (greenFunction z β (σ j.castSucc) (q j.castSucc) (σ j.succ) (q j.succ)
      (hσ Fin.castSucc_lt_succ))
  have hv (a : ℝ) (j : Fin (k + 2)) : v a ((p.castSucc.succ).succAbove j) = q j := by
    simpa only [v, q, Function.comp_apply, Fin.removeNth_insertNth] using
      congr_fun (grid_pad_removeNth p y x (p.insertNth a w)) j
  have hva (a : ℝ) : v a p.castSucc.succ = a := by
    simp only [v, Fin.cons_succ, Fin.snoc_castSucc,
      Fin.insertNth_apply_same]
  have hleft : (p.castSucc.succ).succAbove p.castSucc = p.castSucc.castSucc :=
    Fin.succAbove_succ_self _
  have hright : (p.castSucc.succ).succAbove p.succ = p.succ.succ :=
    Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.succ_castSucc, le_refl])
  have hF (a : ℝ) (j : Fin (k + 1)) (hjp : j ≠ p) :
      F a (p.succ.succAbove j) = H j := by
    obtain ⟨hj0, hj1⟩ := grid_succAbove_adjacent p j hjp
    dsimp only [F, H, σ, Function.comp_apply]
    simp only [← hj0, ← hj1, hv]
  -- Only the two edges meeting at the deleted coordinate depend on it.
  have hprod (a : ℝ) : (∏ i, F a i) =
      F a p.castSucc * F a p.succ * ∏ i : Fin k, H (p.succAbove i) :=
    grid_prod_split p (F a) H (hF a)
  let g (a : ℝ) := greenFunction z β (τ r) a (τ p.succ.succ) (q p.succ)
    (hτ hrt) *
      greenFunction z β (τ p.castSucc.castSucc) (q p.castSucc) (τ r) a
        (hτ hsr)
  have hpair (a : ℝ) : F a p.castSucc * F a p.succ = ENNReal.ofReal (g a) := by
    have hvleft : v a p.castSucc.castSucc = q p.castSucc := by
      simpa only [hleft] using hv a p.castSucc
    have hvright : v a p.succ.succ = q p.succ := by
      simpa only [hright] using hv a p.succ
    dsimp only [F, g]
    simp only [← Fin.succ_castSucc, hvleft, hvright, hva]
    rw [ENNReal.ofReal_mul (grid_green_pos z β hp _ _ _ _ _).le, mul_comm]
  have hg : Measurable (fun a => ENNReal.ofReal (g a)) := by
    exact ((continuous_grid_green z β _ _ _ _ _ continuous_id continuous_const).mul
      (continuous_grid_green z β _ _ _ _ _ continuous_const continuous_id)).measurable.ennreal_ofReal
  -- Chapman–Kolmogorov integrates the two adjacent Green factors.
  have hconv := hCK (τ p.castSucc.castSucc) (q p.castSucc) (τ r)
    (τ p.succ.succ) (q p.succ) (hτ hsr) (hτ hrt)
  have hmerge : (∫⁻ a, ENNReal.ofReal (g a)) = H p := by
    rw [← ofReal_integral_eq_lintegral_ofReal hconv.1
      (ae_of_all _ (fun a => mul_nonneg (grid_green_pos z β hp _ _ _ _ _).le
        (grid_green_pos z β hp _ _ _ _ _).le)), ← hconv.2]
    dsimp only [H, σ, Function.comp_apply]
    simp only [hleft, hright]
  change (∫⁻ a, (∏ i, F a i) / D) = _
  have hden : ENNReal.ofReal (greenFunction z β (σ 0) y
      (σ (Fin.last (k + 1))) x (hσ Fin.last_pos)) = D := by
    dsimp only [D]
    simp only [hσ0, hσlast]
  change (∫⁻ a, (∏ i, F a i) / D) = (∏ j, H j) / _
  rw [hden]
  simp_rw [hprod, hpair, div_eq_mul_inv, mul_assoc]
  rw [lintegral_mul_const _ hg, hmerge, Fin.prod_univ_succAbove H p]
  ac_rfl

/-- Deleting one interior grid point from the endpoint-padded law preserves
the finite-dimensional distributions of `eq:p2pdef`, by `lem:ChaKol`. -/
theorem fullGrid_map_delete {k : ℕ} (z : NormalizedGreenFunction) (β y x : ℝ)
    (hp : ∀ (s y t x : ℝ) (h : s < t), 0 < normalizedGreen z β s y t x h.le) :
    (∀ (s y r t x : ℝ) (hsr : s < r) (hrt : r < t),
      let g := fun a => greenFunction z β r a t x hrt * greenFunction z β s y r a hsr
      Integrable g volume ∧ greenFunction z β s y t x (hsr.trans hrt) = ∫ a, g a) →
    ∀ (τ : Fin (k + 3) → ℝ) (hτ : StrictMono τ) (ι : Fin (k + 2) ↪o Fin (k + 3)),
      ι 0 = 0 → ι (Fin.last (k + 1)) = Fin.last (k + 2) →
      let hσ := hτ.comp ι.strictMono
      ((p2pFiniteDimLaw z β y x τ hτ
        (hp _ _ _ _ (hτ Fin.last_pos))
        (fun _w i => hp _ _ _ _ (hτ (Fin.castSucc_lt_succ (i := i))))).map
          (fun w : Fin (k + 1) → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 3) → ℝ))).map (fun q => q ∘ ι) =
      (p2pFiniteDimLaw z β y x (τ ∘ ι) hσ
        (hp _ _ _ _ (hσ Fin.last_pos))
        (fun _w i => hp _ _ _ _ (hσ (Fin.castSucc_lt_succ (i := i))))).map
          (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)) := by
  intro hCK τ hτ ι h0 hlast
  -- Identify the single omitted interior point.
  obtain ⟨p, rfl⟩ := grid_embedding_eq_succAbove ι h0 hlast
  simp only [Fin.coe_succAboveOrderEmb]
  have hm : Measurable (p.removeNth : (Fin (k + 1) → ℝ) → (Fin k → ℝ)) :=
    measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  have hproj : Measurable (fun q : Fin (k + 3) → ℝ => q ∘ (p.castSucc.succ).succAbove) :=
    measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  -- The interior marginal identity commutes with the pinned endpoints.
  have h := congrArg (fun μ : Measure (Fin k → ℝ) =>
    μ.map (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ))) (grid_map_removeNth z β y x hp hCK τ hτ p)
  rw [Measure.map_map (continuous_grid_pad y x).measurable hm] at h
  rw [Measure.map_map hproj (continuous_grid_pad y x).measurable]
  convert h using 1
  congr 1
  funext w
  exact grid_pad_removeNth p y x w

end GreensCDRP

end
