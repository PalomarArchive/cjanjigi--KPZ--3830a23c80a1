module

public import GreensCDRP.Frozen.Polymer.P2PFiniteDimLaw
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Tactic

/-! Routine grid and Cauchy–Schwarz details for `eq:Q2pt`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal NNReal

/-- For `eq:Q2pt`, retain the endpoints and the two observations, including endpoint cases. -/
theorem exists_pair_subgrid {k : ℕ} (i j : Fin (k + 2)) (hij : i < j) :
    ∃ m : ℕ, m ≤ 2 ∧ ∃ ι : Fin (m + 2) ↪o Fin (k + 2),
      ι 0 = 0 ∧ ι (Fin.last (m + 1)) = Fin.last (k + 1) ∧
      ∃ a b : Fin (m + 2), ι a = i ∧ ι b = j ∧
        ∀ c, c = 0 ∨ c = Fin.last (m + 1) ∨ c = a ∨ c = b := by
  -- The retained grid has zero, one, or two interior observations.
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = Fin.last (k + 1)
    · subst j
      let e : Fin 2 ↪o Fin (k + 2) := OrderEmbedding.ofStrictMono
        ![0, Fin.last (k + 1)] (Fin.strictMono_iff_lt_succ.mpr (by
          intro c; fin_cases c; exact hij))
      refine ⟨0, by omega, e, rfl, rfl, 0, 1, rfl, rfl, ?_⟩
      intro c; fin_cases c <;> simp

    · have hjlast : j < Fin.last (k + 1) := lt_of_le_of_ne (Fin.le_last j) hj
      let e : Fin 3 ↪o Fin (k + 2) := OrderEmbedding.ofStrictMono
        ![0, j, Fin.last (k + 1)] (Fin.strictMono_iff_lt_succ.mpr (by
          intro c; fin_cases c
          · exact hij
          · exact hjlast))
      refine ⟨1, by omega, e, rfl, rfl, 0, 1, rfl, rfl, ?_⟩
      intro c; fin_cases c <;> simp
  · have hi0 : 0 < i := lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)
    by_cases hj : j = Fin.last (k + 1)
    · subst j
      let e : Fin 3 ↪o Fin (k + 2) := OrderEmbedding.ofStrictMono
        ![0, i, Fin.last (k + 1)] (Fin.strictMono_iff_lt_succ.mpr (by
          intro c; fin_cases c
          · exact hi0
          · exact hij))
      refine ⟨1, by omega, e, rfl, rfl, 1, 2, rfl, rfl, ?_⟩
      intro c; fin_cases c <;> simp
    · have hjlast : j < Fin.last (k + 1) := lt_of_le_of_ne (Fin.le_last j) hj
      let e : Fin 4 ↪o Fin (k + 2) := OrderEmbedding.ofStrictMono
        ![0, i, j, Fin.last (k + 1)] (Fin.strictMono_iff_lt_succ.mpr (by
          intro c; fin_cases c
          · exact hi0
          · exact hij
          · exact hjlast))
      refine ⟨2, le_rfl, e, rfl, rfl, 1, 2, rfl, rfl, ?_⟩
      intro c; fin_cases c <;> simp

/-- Projection of the endpoint-padded laws preserves every measurable pair test,
as used before the density estimate in `eq:Q2pt`. -/
theorem pair_lintegral_eq_of_fullGrid_map {k m : ℕ}
    (μ : Measure (Fin k → ℝ)) (ν : Measure (Fin m → ℝ)) (y x : ℝ)
    (ι : Fin (m + 2) ↪o Fin (k + 2)) (i j : Fin (k + 2)) (a b : Fin (m + 2))
    (ha : ι a = i) (hb : ι b = j)
    (hmap : ((μ.map (fun w : Fin k → ℝ =>
        (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ))).map (fun q => q ∘ ι)) =
      ν.map (fun w : Fin m → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (m + 2) → ℝ)))
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f ((Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i,
      (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) j) ∂μ) =
    ∫⁻ w, f ((Fin.cons y (Fin.snoc w x) : Fin (m + 2) → ℝ) a,
      (Fin.cons y (Fin.snoc w x) : Fin (m + 2) → ℝ) b) ∂ν := by
  have hpad (n : ℕ) : Measurable (fun w : Fin n → ℝ =>
      (Fin.cons y (Fin.snoc w x) : Fin (n + 2) → ℝ)) :=
    (continuous_const.finCons (continuous_id.finSnoc continuous_const)).measurable
  have hproj : Measurable (fun q : Fin (k + 2) → ℝ => q ∘ ι) := by fun_prop
  have htest : Measurable (fun q : Fin (m + 2) → ℝ => f (q a, q b)) :=
    hf.comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
  have heq := congrArg (fun ρ : Measure (Fin (m + 2) → ℝ) =>
    ∫⁻ q, f (q a, q b) ∂ρ) hmap
  have hbig : Measurable (fun q : Fin (k + 2) → ℝ => f (q i, q j)) :=
    hf.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  rw [lintegral_map htest hproj] at heq
  simp only [Function.comp_apply, ha, hb] at heq
  rw [lintegral_map hbig (hpad k), lintegral_map htest (hpad m)] at heq
  exact heq

/-- The retained-grid quartic product in `eq:Q2pt` is bounded by the fourth power
of the weight involving just the endpoints and the two observations. -/
theorem pair_grid_weight_le {m : ℕ} (hm : m ≤ 2) (y x : ℝ) (w : Fin m → ℝ)
    (a b : Fin (m + 2))
    (hcover : ∀ c, c = 0 ∨ c = Fin.last (m + 1) ∨ c = a ∨ c = b) :
    let z : Fin (m + 2) → ℝ := Fin.cons y (Fin.snoc w x)
    (∏ c : Fin (m + 1), (1 + |z c.succ| ^ (4 : ℝ) + |z c.castSucc| ^ (4 : ℝ))) ≤
      (1 + |x|^4 + |y|^4 + |z a|^4 + |z b|^4)^4 := by
  dsimp only
  simp only [Real.rpow_ofNat]
  let z : Fin (m + 2) → ℝ := Fin.cons y (Fin.snoc w x)
  let S : ℝ := 1 + |x|^(4 : ℕ) + |y|^(4 : ℕ) + |z a|^(4 : ℕ) + |z b|^(4 : ℕ)
  have hS : 1 ≤ S := by
    dsimp only [S]
    linarith only [pow_nonneg (abs_nonneg x) 4, pow_nonneg (abs_nonneg y) 4,
      pow_nonneg (abs_nonneg (z a)) 4, pow_nonneg (abs_nonneg (z b)) 4]
  have hfactor (c d : Fin (m + 2)) (hcd : c ≠ d) :
      1 + |z c| ^ (4 : ℕ) + |z d| ^ (4 : ℕ) ≤ S := by
    have hz0 : z 0 = y := rfl
    have hzlast : z (Fin.last (m + 1)) = x := by simp [z]
    have hx4 := pow_nonneg (abs_nonneg x) 4
    have hy4 := pow_nonneg (abs_nonneg y) 4
    have ha4 := pow_nonneg (abs_nonneg (z a)) 4
    have hb4 := pow_nonneg (abs_nonneg (z b)) 4
    rcases hcover c with hc | hc | hc | hc <;>
      rcases hcover d with hd | hd | hd | hd <;>
      subst c <;> subst d
    all_goals simp only [ne_eq, not_true_eq_false] at hcd
    all_goals
      dsimp only [S]
      simp only [hz0, hzlast] at *
      linarith only [hx4, hy4, ha4, hb4]
  calc
    _ ≤ ∏ _c : Fin (m + 1), S := Finset.prod_le_prod₀
      (fun _ _ => by positivity)
      (fun c _ => hfactor c.succ c.castSucc (ne_of_gt Fin.castSucc_lt_succ))
    _ = S ^ (m + 1) := by simp
    _ ≤ S ^ 4 := pow_le_pow_right₀ hS (by omega)

/-- Cauchy–Schwarz and the eighth weight moment yield the degree-sixteen endpoint
factor in `eq:Q2pt`. -/
theorem pair_weight_cauchySchwarz {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (H : α → ℝ≥0∞) (V : α → ℝ) (hH : Measurable H) (hV : Measurable V)
    (hV0 : ∀ w, 0 ≤ V w) (D x y : ℝ) (hD : 0 < D)
    (hmoment : (∫⁻ w, ENNReal.ofReal (V w ^ 8) ∂μ) ≤
      ENNReal.ofReal (D * (1 + |x| ^ (32 : ℝ) + |y| ^ (32 : ℝ)))) :
    (∫⁻ w, ENNReal.ofReal (V w ^ 4) * H w ∂μ) ≤
      ENNReal.ofReal ((D + 1) * (1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ))) *
        (∫⁻ w, H w ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  -- Apply the library Cauchy–Schwarz inequality at the two conjugate exponents.
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (ENNReal.measurable_ofReal.comp (hV.pow_const 4)).aemeasurable hH.aemeasurable
  simp only [Function.comp_apply, Pi.mul_apply] at hcs
  have hpow (w : α) : ENNReal.ofReal (V w ^ 4) ^ (2 : ℝ) =
      ENNReal.ofReal (V w ^ 8) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (pow_nonneg (hV0 w) 4), ← pow_mul]
  simp_rw [hpow] at hcs
  -- The square of the degree-sixteen weight dominates the degree-thirty-two one.
  have hxy : 1 + |x| ^ (32 : ℝ) + |y| ^ (32 : ℝ) ≤
      (1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ)) ^ 2 := by
    simp only [Real.rpow_ofNat]
    nlinarith only [pow_nonneg (abs_nonneg x) 16, pow_nonneg (abs_nonneg y) 16,
      mul_nonneg (pow_nonneg (abs_nonneg x) 16) (pow_nonneg (abs_nonneg y) 16)]
  have hDsq : D ≤ (D + 1) ^ 2 := by nlinarith only [sq_nonneg D, hD]
  have hbound : D * (1 + |x| ^ (32 : ℝ) + |y| ^ (32 : ℝ)) ≤
      ((D + 1) * (1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ))) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul hDsq hxy (by positivity) (by positivity)
  have hroot := ENNReal.rpow_le_rpow
    (hmoment.trans (ENNReal.ofReal_le_ofReal hbound)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_two,
    ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hroot
  simpa only [ENNReal.rpow_two] using
    hcs.trans (mul_le_mul' hroot le_rfl)

end GreensCDRP
