module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import GreensCDRP.Polymer.IntervalGrid
public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import GreensCDRP.Polymer.HolderFromIncrements
import Mathlib.Tactic

/-! Arithmetic for the quantitative KC application in `lem:Qbridge(i)`. -/

@[expose] public section

namespace GreensCDRP

open Set MeasureTheory
open scoped ENNReal

/-- In `lem:Qbridge(i)`, the chosen moment order is admissible for quantitative KC. -/
theorem qbridge_moment_order_admissible (η ε : ℝ)
    (hη : η ∈ Ioo 0 (1 / 2)) (hε : ε ∈ Ioo 0 1) :
    4 < (4 + 2 * ε) / (1 - 2 * η) ∧
      η ∈ Ioo 0 (1 / 2 - 2 / ((4 + 2 * ε) / (1 - 2 * η))) := by
  have hd : 0 < 1 - 2 * η := by linarith only [hη.2]
  have hn : 0 < 4 + 2 * ε := by linarith only [hε.1]
  -- The positive epsilon gives strict slack above the KC threshold.
  constructor
  · apply (lt_div_iff₀ hd).2
    nlinarith only [hε.1, hη.1]
  · refine ⟨hη.1, ?_⟩
    rw [div_div_eq_mul_div]
    have hslack : 2 * (1 - 2 * η) / (4 + 2 * ε) < 1 / 2 - η := by
      apply (div_lt_iff₀ hn).2
      nlinarith only [mul_pos hε.1 hd]
    linarith only [hslack]

/-- In `lem:Qbridge(i)`, positive duration powers are bounded on the time window. -/
theorem qbridge_duration_rpow_le (T s t η : ℝ)
    (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) (hst : s < t)
    (hη : η ∈ Ioo 0 (1 / 2)) :
    (t - s) ^ (1 / 2 - η) ≤ (2 * T) ^ (1 / 2 - η) := by
  -- The interval lies in the window, so its length is at most twice its radius.
  have hlen : t - s ≤ 2 * T := by linarith only [hs.1, ht.2]
  exact Real.rpow_le_rpow (sub_pos.mpr hst).le hlen (by linarith only [hη.2])

/-- In `eq:Q2pt`, any ordered observation pair belongs to a finite grid with both endpoints. -/
theorem qbridge_exists_pair_grid {s t : ℝ} (h : s < t)
    (u v : ↥(Icc s t)) (huv : u < v) :
    ∃ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)), StrictMono τ ∧
      τ 0 = ⟨s, le_rfl, h.le⟩ ∧ τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩ ∧
      ∃ i j, i < j ∧ τ i = u ∧ τ j = v := by
  exact exists_grid_containing_pair h u v huv

/-- `eq:Q2pt` and `lem:Qbridge(i)`: transfer a grid increment moment to the continuous path law, including boundary observations. -/
theorem qbridge_path_increment_of_grid
    (h_pad : ∀
    (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s < t)
    (hp : ∀ (s y t x : ℝ) (h : s < t),
      0 < normalizedGreen z β s y t x h.le)
    (Q : PathLaw s t) (_hQ : IsP2PPolymer z β s y t x h Q)
    (_hpins : Q.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧
      Q.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1)
    {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
    (_hleft : τ 0 = ⟨s, le_rfl, h.le⟩)
    (_hright : τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩),
    pathMarginal Q τ =
      (p2pFiniteDimLaw z β y x (Subtype.val ∘ τ)
        ((Subtype.strictMono_coe _).comp hτ)
        (hp _ _ _ _ (hτ (show (0 : Fin (k + 2)) < Fin.last (k + 1) by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega)))
        (fun w i => hp _ _ _ _ (hτ Fin.castSucc_lt_succ))).map
        (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)))
    (z : NormalizedGreenFunction) (β s y t x γ C : ℝ) (h : s < t)
    (hp : ∀ (s y t x : ℝ) (h : s < t), 0 < normalizedGreen z β s y t x h.le)
    (Q : PathLaw s t) (hQ : IsP2PPolymer z β s y t x h Q)
    (hpins : Q.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧
      Q.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1)
    {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
    (hl : τ 0 = ⟨s, le_rfl, h.le⟩) (hr : τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩)
    (hraw : ∃ hden hstep,
      let R := p2pFiniteDimLaw z β y x (Subtype.val ∘ τ)
        ((Subtype.strictMono_coe _).comp hτ) hden hstep
      ∀ i j : Fin (k + 2), i < j →
        let q := fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)
        Integrable (fun w => |q w j - q w i| ^ γ) R ∧
        (∫ w, |q w j - q w i| ^ γ ∂R) ≤
          C * |(τ j).1 - (τ i).1| ^ (γ / 2) * (1 + |x| ^ (16 + γ) + |y| ^ (16 + γ)))
    (i j : Fin (k + 2)) (hij : i < j) :
    (∫⁻ X, ENNReal.ofReal (|X (τ i) - X (τ j)| ^ γ) ∂Q.toMeasure) ≤
      ENNReal.ofReal ((C * (1 + |x| ^ (16 + γ) + |y| ^ (16 + γ))) * dist (τ i) (τ j) ^ (γ / 2)) := by
  let σ := Subtype.val ∘ τ
  have hσ : StrictMono σ := (Subtype.strictMono_coe _).comp hτ
  obtain ⟨hden, hstep, hb⟩ := hraw
  obtain ⟨hint, hbound⟩ := hb i j hij
  let f : (Fin (k + 2) → ℝ) → ℝ≥0∞ := fun w => ENNReal.ofReal (|w j - w i| ^ γ)
  have hf : Measurable f := by
    have hsub : Measurable (fun w : Fin (k + 2) → ℝ => w j - w i) :=
      (measurable_pi_apply j).sub (measurable_pi_apply i)
    exact (hsub.norm.pow_const γ).ennreal_ofReal
  have hgrid : Measurable (pathGrid τ) := Measurable.of_eval fun a =>
    ContinuousMap.measurable_eval (τ a)
  have hpad : Measurable (fun w : Fin k → ℝ =>
      (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)) := by
    fun_prop
  have hmarg := h_pad z β s y t x h hp Q hQ hpins τ hτ hl hr
  have heq : (∫⁻ X, ENNReal.ofReal (|X (τ i) - X (τ j)| ^ γ) ∂Q.toMeasure) =
      ∫⁻ w, ENNReal.ofReal
        (|(Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) j -
          (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i| ^ γ)
        ∂p2pFiniteDimLaw z β y x σ hσ hden hstep := by
    calc
      _ = ∫⁻ w, f w ∂pathMarginal Q τ := by
        rw [pathMarginal, lintegral_map hf hgrid]
        simp only [f, pathGrid, abs_sub_comm]
      _ = _ := by
        rw [hmarg, lintegral_map hf hpad]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun w => Real.rpow_nonneg (abs_nonneg _) _)]
  refine (ENNReal.ofReal_le_ofReal hbound).trans (ENNReal.ofReal_le_ofReal ?_)
  have hdist : |(τ j).1 - (τ i).1| = dist (τ i) (τ j) := abs_sub_comm _ _
  rw [hdist]
  exact le_of_eq (by ring)

/-- `lem:Qbridge(i)` and E5: raw grid bounds, pins, and the P-PAD-MARGINAL interface imply the deterministic Hölder estimate. -/
theorem qbridge_holder_bound_of_raw
    (h_pad : ∀
    (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s < t)
    (hp : ∀ (s y t x : ℝ) (h : s < t),
      0 < normalizedGreen z β s y t x h.le)
    (Q : PathLaw s t) (_hQ : IsP2PPolymer z β s y t x h Q)
    (_hpins : Q.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧
      Q.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1)
    {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
    (_hleft : τ 0 = ⟨s, le_rfl, h.le⟩)
    (_hright : τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩),
    pathMarginal Q τ =
      (p2pFiniteDimLaw z β y x (Subtype.val ∘ τ)
        ((Subtype.strictMono_coe _).comp hτ)
        (hp _ _ _ _ (hτ (show (0 : Fin (k + 2)) < Fin.last (k + 1) by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega)))
        (fun w i => hp _ _ _ _ (hτ Fin.castSucc_lt_succ))).map
        (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)))
    (z : NormalizedGreenFunction) (T B η ε δ : ℝ) (hT : 1 < T)
    (hη : η ∈ Ioo 0 (1 / 2)) (hε : ε ∈ Ioo 0 1)
    (hraw : ∀ γ : ℝ, 1 < γ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ),
          τ 0 ∈ Set.Icc (-T) T → τ (Fin.last (k + 1)) ∈ Set.Icc (-T) T →
          δ ≤ τ (Fin.last (k + 1)) - τ 0 →
        ∀ (y x β : ℝ), β ∈ Set.Icc (-B) B →
          ∃ hden hstep,
            let Q := p2pFiniteDimLaw z β y x τ hτ hden hstep
            ∀ (i j : Fin (k + 2)), i < j →
              let z := fun (w : Fin k → ℝ) =>
                (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)
              let moment := fun (w : Fin k → ℝ) => |z w j - z w i| ^ γ
              Integrable moment Q ∧
                (∫ w, moment w ∂Q) ≤
                  C * |τ j - τ i| ^ (γ / 2) * (1 + |x| ^ (16 + γ) + |y| ^ (16 + γ)))
    (hpos : ∀ (s y t x β : ℝ) (h : s ≤ t), 0 < z (⟨(s, y, t, x), h⟩, β))
    (hpins : ∀ (β s y t x : ℝ) (h : s < t) (Q : PathLaw s t),
      IsP2PPolymer z β s y t x h Q →
        Q.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧
        Q.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1) :
      ∃ K : ℝ, 0 < K ∧
        ∀ (β s y t x : ℝ) (h : s < t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
          β ∈ Icc (-B) B → δ ≤ t - s →
          ∀ Q : PathLaw s t,
            IsP2PPolymer z β s y t x h Q →
              (∫⁻ X, pathHolderSeminorm η X ∂Q.toMeasure) ≤
              ENNReal.ofReal (K * (1 + |x| ^ ((4 + 2 * ε) / (1 - 2 * η) + 16) +
                |y| ^ ((4 + 2 * ε) / (1 - 2 * η) + 16))) := by
  let γ := (4 + 2 * ε) / (1 - 2 * η)
  obtain ⟨hγ4, hηγ⟩ := qbridge_moment_order_admissible η ε hη hε
  have hγ : 1 < γ := lt_trans (by norm_num) hγ4
  obtain ⟨C, hC, hCbound⟩ := hraw γ hγ
  obtain ⟨D, hD, hKC⟩ := lintegral_pathHolder_le_of_increment_bound η γ hγ4 hηγ
  let L := (2 * T) ^ (1 / 2 - η)
  have hL : 0 < L := Real.rpow_pos_of_pos (by linarith only [hT]) _
  refine ⟨D * C ^ (1 / γ) * L, mul_pos (mul_pos hD (Real.rpow_pos_of_pos hC _)) hL, ?_⟩
  intro β s y t x h hs ht hβ hδst Q hQ
  let S := 1 + |x| ^ (16 + γ) + |y| ^ (16 + γ)
  have hS : 1 ≤ S := by
    dsimp [S]
    linarith only [Real.rpow_nonneg (abs_nonneg x) (16 + γ),
      Real.rpow_nonneg (abs_nonneg y) (16 + γ)]
  have hp : ∀ (s y t x : ℝ) (h : s < t),
      0 < normalizedGreen z β s y t x h.le := fun s y t x h =>
    hpos s y t x β h.le
  -- Transfer the raw finite-grid estimate, retaining pairs at either boundary.
  have hinc_ordered : ∀ (u v : ↥(Icc s t)), u < v →
      (∫⁻ X, ENNReal.ofReal (|X u - X v| ^ γ) ∂Q.toMeasure) ≤
        ENNReal.ofReal ((C * S) * dist u v ^ (γ / 2)) := by
    intro u v huv
    obtain ⟨k, τ, hτ, hl, hr, i, j, hij, hi, hj⟩ := qbridge_exists_pair_grid h u v huv
    let σ := Subtype.val ∘ τ
    have hσ : StrictMono σ := (Subtype.strictMono_coe _).comp hτ
    have hsσ : σ 0 ∈ Icc (-T) T := by simpa only [σ, Function.comp_apply, hl] using hs
    have htσ : σ (Fin.last (k + 1)) ∈ Icc (-T) T := by
      simpa only [σ, Function.comp_apply, hr] using ht
    have hdσ : δ ≤ σ (Fin.last (k + 1)) - σ 0 := by
      simpa only [σ, Function.comp_apply, hl, hr] using hδst
    have hrawgrid := hCbound k σ hσ hsσ htσ hdσ y x β hβ
    have hb := qbridge_path_increment_of_grid h_pad z β s y t x γ C h hp Q hQ
      (hpins β s y t x h Q hQ) τ hτ hl hr hrawgrid i j hij
    simpa only [hi, hj, S] using hb

  have hinc : ∀ u v : ↥(Icc s t),
      (∫⁻ X, ENNReal.ofReal (|X u - X v| ^ γ) ∂Q.toMeasure) ≤
        ENNReal.ofReal ((C * S) * dist u v ^ (γ / 2)) := by
    intro u v
    rcases lt_trichotomy u v with huv | huv | huv
    · exact hinc_ordered u v huv
    · subst v
      simp only [sub_self, abs_zero, Real.zero_rpow (by linarith only [hγ] : γ ≠ 0),
        ENNReal.ofReal_zero, lintegral_zero, dist_self,
        Real.zero_rpow (by linarith only [hγ] : γ / 2 ≠ 0), mul_zero, le_refl]
    · simpa only [abs_sub_comm, dist_comm] using hinc_ordered v u huv
  -- Apply quantitative KC at the source's moment order and take its moment root.
  have hholder := hKC s t h Q (C * S) (mul_nonneg hC.le (le_trans zero_le_one hS)) hinc
  have hroot : (C * S) ^ (1 / γ) ≤ C ^ (1 / γ) * S := by
    rw [Real.mul_rpow hC.le (le_trans zero_le_one hS)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le hS
        ((div_le_one (lt_trans zero_lt_one hγ)).2 hγ.le))
      (Real.rpow_nonneg hC.le _)
  -- Bound the positive duration power at 2T and keep the printed spatial exponent.
  refine hholder.trans (ENNReal.ofReal_le_ofReal ?_)
  have hd := qbridge_duration_rpow_le T s t η hs ht h hη
  have hb := mul_le_mul
    (mul_le_mul_of_nonneg_left hroot hD.le) hd
    (Real.rpow_nonneg (sub_pos.mpr h).le _) (by positivity : 0 ≤ D * (C ^ (1 / γ) * S))
  have hspatial : S = 1 + |x| ^ (γ + 16) + |y| ^ (γ + 16) := by
    dsimp only [S]
    rw [add_comm 16 γ]
  calc
    D * (C * S) ^ (1 / γ) * (t - s) ^ (1 / 2 - η)
        ≤ D * (C ^ (1 / γ) * S) * L := hb
    _ = (D * C ^ (1 / γ) * S) * L := by
      rw [mul_assoc D (C ^ (1 / γ)) S]
    _ = (D * C ^ (1 / γ) * L) * S :=
      mul_right_comm (D * C ^ (1 / γ)) S L
    _ = _ := congrArg (fun a : ℝ => (D * C ^ (1 / γ) * L) * a) hspatial


end GreensCDRP
