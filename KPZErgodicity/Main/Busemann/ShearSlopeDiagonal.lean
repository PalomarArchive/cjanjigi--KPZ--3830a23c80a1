module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Deterministic selection of slopes and source times for the shear limit. -/

@[expose] public section

open Filter
open scoped Topology

namespace KPZErgodicity

-- Select rational slopes on the requested strict side.
private theorem exists_rational_side_sequence (a σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ p : ℕ → ℚ, (∀ n, 0 < σ * ((p n : ℝ) - a)) ∧
      Tendsto (fun n => (p n : ℝ)) atTop (nhds a) := by
  rcases hσ with rfl | rfl
  · obtain ⟨p, _, hp, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto a
    refine ⟨p, ?_, hlim⟩
    intro n
    simpa only [one_mul, sub_pos] using hp n
  · obtain ⟨p, _, hp, hlim⟩ := Real.exists_seq_rat_strictMono_tendsto a
    refine ⟨p, ?_, hlim⟩
    intro n
    simpa only [neg_one_mul, neg_sub, sub_pos] using hp n

-- Bracket a shifted slope without reversing numerical order on the negative side.
private theorem exists_rational_side_bracket (a z σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hz : 0 < σ * (z - a)) :
    ∃ lo hi : ℚ, (lo : ℝ) < z ∧ z < (hi : ℝ) ∧
      0 < σ * ((lo : ℝ) - a) ∧ 0 < σ * ((hi : ℝ) - a) ∧
      min a (2 * z - a) < (lo : ℝ) ∧ (hi : ℝ) < max a (2 * z - a) := by
  rcases hσ with rfl | rfl
  · have haz : a < z := by linarith
    have hza : z < 2 * z - a := by linarith
    obtain ⟨lo, hlo, hloz⟩ := exists_rat_btwn haz
    obtain ⟨hi, hzhi, hhi⟩ := exists_rat_btwn hza
    refine ⟨lo, hi, hloz, hzhi, ?_, ?_, ?_, ?_⟩
    · simpa only [one_mul, sub_pos] using hlo
    · simp only [one_mul, sub_pos]; linarith
    · simpa only [min_eq_left (by linarith : a ≤ 2 * z - a)] using hlo
    · simpa only [max_eq_right (by linarith : a ≤ 2 * z - a)] using hhi
  · have hza : z < a := by linarith
    have haz : 2 * z - a < z := by linarith
    obtain ⟨lo, hlo, hloz⟩ := exists_rat_btwn haz
    obtain ⟨hi, hzhi, hhi⟩ := exists_rat_btwn hza
    refine ⟨lo, hi, hloz, hzhi, ?_, ?_, ?_, ?_⟩
    · simp only [neg_one_mul, neg_sub, sub_pos]; linarith
    · simpa only [neg_one_mul, neg_sub, sub_pos] using hhi
    · simpa only [min_eq_right (by linarith : 2 * z - a ≤ a)] using hlo
    · simpa only [max_eq_left (by linarith : 2 * z - a ≤ a)] using hhi

-- Squeezing the brackets makes them converge to the same shifted slope.
private theorem exists_rational_side_bracket_sequence (a σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (z : ℕ → ℝ) (hz : ∀ n, 0 < σ * (z n - a))
    (hzlim : Tendsto z atTop (nhds a)) :
    ∃ lo hi : ℕ → ℚ,
      (∀ n, (lo n : ℝ) < z n ∧ z n < (hi n : ℝ) ∧
        0 < σ * ((lo n : ℝ) - a) ∧ 0 < σ * ((hi n : ℝ) - a)) ∧
      Tendsto (fun n => (lo n : ℝ)) atTop (nhds a) ∧
      Tendsto (fun n => (hi n : ℝ)) atTop (nhds a) := by
  have hex n := exists_rational_side_bracket a (z n) σ hσ (hz n)
  choose lo hi h using hex
  have htwo : Tendsto (fun n => 2 * z n - a) atTop (nhds a) := by
    have ht := ((tendsto_const_nhds (x := (2 : ℝ))).mul hzlim).sub
      (tendsto_const_nhds (x := a))
    have heq : 2 * a - a = a := by ring
    simpa only [heq] using ht
  have hmin : Tendsto (fun n => min a (2 * z n - a)) atTop (nhds a) := by
    simpa only [min_self] using (tendsto_const_nhds (x := a)).min htwo
  have hmax : Tendsto (fun n => max a (2 * z n - a)) atTop (nhds a) := by
    simpa only [max_self] using (tendsto_const_nhds (x := a)).max htwo
  refine ⟨lo, hi, fun n => ⟨(h n).1, (h n).2.1, (h n).2.2.1, (h n).2.2.2.1⟩, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hmin hzlim
      (fun n => (h n).2.2.2.2.1.le) (fun n => (h n).1.le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hzlim hmax
      (fun n => (h n).2.1.le) (fun n => (h n).2.2.2.2.2.le)

-- Choose a strictly increasing common time above each eventual threshold.
private theorem exists_strictMono_eventually (P : ℕ → ℕ → Prop)
    (hP : ∀ n, ∀ᶠ m in atTop, P n m) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ n, P n (N n) := by
  have hthreshold : ∀ n, ∃ k, ∀ m ≥ k, P n m := by
    intro n
    exact eventually_atTop.1 (hP n)
  choose k hk using hthreshold
  let N : ℕ → ℕ := fun n => Nat.rec (k 0) (fun i v => max (k (i + 1)) (v + 1)) n
  have hNk : ∀ n, k n ≤ N n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have hmono : StrictMono N := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact lt_of_lt_of_le (Nat.lt_succ_self (N n)) (le_max_right _ _)
  exact ⟨N, hmono, fun n => hk n (N n) (hNk n)⟩

-- A vanishing diagonal error preserves the limit of the moving profiles.
private theorem tendsto_of_diagonal_error (f b : ℕ → ℝ) (a : ℝ)
    (hb : Tendsto b atTop (nhds a))
    (herr : ∀ n, dist (f n) (b n) < 1 / ((n : ℝ) + 1)) :
    Tendsto f atTop (nhds a) := by
  have hdist : Tendsto (fun n => dist (f n) (b n)) atTop (nhds 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => dist_nonneg)
      (fun n => (herr n).le)
  have hsub : Tendsto (fun n => f n - b n) atTop (nhds 0) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simpa only [Real.dist_eq, sub_zero] using hdist
  have := hsub.add hb
  simpa only [zero_add, sub_add_cancel] using this

/-- Rational slopes and a common source-time diagonal for the shear limit
(`cor:what->w`, `bus-shear`, step 2). -/
theorem shear_slope_common_diagonal
    (lam c r s σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (F₀ F₁ : ℚ → ℕ → Fin 4 → ℝ)
    (B₀ B₁ : ℚ → Fin 4 → ℝ) (A₀ A₁ : Fin 4 → ℝ)
    (hpoint₀ : ∀ q j, Tendsto (fun m => F₀ q m j) atTop (nhds (B₀ q j)))
    (hpoint₁ : ∀ q j, Tendsto (fun m => F₁ q m j) atTop (nhds (B₁ q j)))
    (hside₀ : ∀ p : ℕ → ℚ,
      (∀ n, 0 < σ * ((p n : ℝ) - lam)) →
      Tendsto (fun n => (p n : ℝ)) atTop (nhds lam) →
      ∀ j, Tendsto (fun n => B₀ (p n) j) atTop (nhds (A₀ j)))
    (hside₁ : ∀ p : ℕ → ℚ,
      (∀ n, 0 < σ * ((p n : ℝ) - (lam + c))) →
      Tendsto (fun n => (p n : ℝ)) atTop (nhds (lam + c)) →
      ∀ j, Tendsto (fun n => B₁ (p n) j) atTop (nhds (A₁ j))) :
    ∃ p lo hi : ℕ → ℚ, ∃ N : ℕ → ℕ,
      StrictMono N ∧ (∀ n, -(N n : ℝ) < s) ∧
      (∀ n, 0 < σ * ((p n : ℝ) - lam)) ∧
      (∀ n, 0 < σ * ((lo n : ℝ) - (lam + c))) ∧
      (∀ n, 0 < σ * ((hi n : ℝ) - (lam + c))) ∧
      Tendsto (fun n => (p n : ℝ)) atTop (nhds lam) ∧
      Tendsto (fun n => (lo n : ℝ)) atTop (nhds (lam + c)) ∧
      Tendsto (fun n => (hi n : ℝ)) atTop (nhds (lam + c)) ∧
      (∀ n, (lo n : ℝ) * (N n : ℝ) ≤
        ((p n : ℝ) + c) * (N n : ℝ) + c * r ∧
        ((p n : ℝ) + c) * (N n : ℝ) + c * r ≤
          (hi n : ℝ) * (N n : ℝ)) ∧
      (∀ j, Tendsto (fun n => F₀ (p n) (N n) j) atTop (nhds (A₀ j))) ∧
      (∀ j, Tendsto (fun n => F₁ (lo n) (N n) j) atTop (nhds (A₁ j))) ∧
      (∀ j, Tendsto (fun n => F₁ (hi n) (N n) j) atTop (nhds (A₁ j))) := by
  -- Choose original slopes and ordered same-side shifted brackets.
  obtain ⟨p₀, hp₀, hp₀conv⟩ := exists_rational_side_sequence lam σ hσ
  have hz : ∀ n, 0 < σ * (((p₀ n : ℝ) + c) - (lam + c)) := by
    intro n
    convert hp₀ n using 1
    ring
  have hzconv : Tendsto (fun n => (p₀ n : ℝ) + c) atTop (nhds (lam + c)) :=
    hp₀conv.add_const c
  obtain ⟨lo₀, hi₀, hbr₀, hlo₀conv, hhi₀conv⟩ :=
    exists_rational_side_bracket_sequence (lam + c) σ hσ _ hz hzconv
  -- Reindex the three sequences into the prescribed shrinking neighborhoods.
  have hsmall : ∀ n : ℕ, ∀ᶠ k : ℕ in atTop,
      dist (p₀ k : ℝ) lam < 1 / ((n : ℝ) + 1) ∧
      dist (lo₀ k : ℝ) (lam + c) < 1 / ((n : ℝ) + 1) ∧
      dist (hi₀ k : ℝ) (lam + c) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    filter_upwards [Metric.tendsto_nhds.1 hp₀conv _ hε,
      Metric.tendsto_nhds.1 hlo₀conv _ hε, Metric.tendsto_nhds.1 hhi₀conv _ hε]
      with k hp hl hh
    exact ⟨hp, hl, hh⟩
  obtain ⟨K, _, hK⟩ := exists_strictMono_eventually _ hsmall
  let p := p₀ ∘ K
  let lo := lo₀ ∘ K
  let hi := hi₀ ∘ K
  have hp : ∀ n, 0 < σ * ((p n : ℝ) - lam) := fun n => hp₀ (K n)
  have hbr : ∀ n, (lo n : ℝ) < (p n : ℝ) + c ∧ (p n : ℝ) + c < (hi n : ℝ) ∧
      0 < σ * ((lo n : ℝ) - (lam + c)) ∧
      0 < σ * ((hi n : ℝ) - (lam + c)) := fun n => hbr₀ (K n)
  have hpconv : Tendsto (fun n => (p n : ℝ)) atTop (nhds lam) :=
    tendsto_of_diagonal_error _ _ _ tendsto_const_nhds (fun n => (hK n).1)
  have hloconv : Tendsto (fun n => (lo n : ℝ)) atTop (nhds (lam + c)) :=
    tendsto_of_diagonal_error _ _ _ tendsto_const_nhds (fun n => (hK n).2.1)
  have hhiconv : Tendsto (fun n => (hi n : ℝ)) atTop (nhds (lam + c)) :=
    tendsto_of_diagonal_error _ _ _ tendsto_const_nhds (fun n => (hK n).2.2)
  -- All finite pointwise errors and the two gap estimates hold eventually.
  have hevent : ∀ n, ∀ᶠ m : ℕ in atTop,
      -(m : ℝ) < s ∧
      (lo n : ℝ) * (m : ℝ) ≤ ((p n : ℝ) + c) * (m : ℝ) + c * r ∧
      ((p n : ℝ) + c) * (m : ℝ) + c * r ≤ (hi n : ℝ) * (m : ℝ) ∧
      ∀ j, dist (F₀ (p n) m j) (B₀ (p n) j) < 1 / ((n : ℝ) + 1) ∧
        dist (F₁ (lo n) m j) (B₁ (lo n) j) < 1 / ((n : ℝ) + 1) ∧
        dist (F₁ (hi n) m j) (B₁ (hi n) j) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hg₀ : 0 < ((p n : ℝ) + c) - (lo n : ℝ) := sub_pos.mpr (hbr n).1
    have hg₁ : 0 < (hi n : ℝ) - ((p n : ℝ) + c) := sub_pos.mpr (hbr n).2.1
    have hm : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have htime := (tendsto_atTop.1 hm) (-s + 1)
    have hgap₀ := (tendsto_atTop.1 (hm.const_mul_atTop hg₀)) (-c * r)
    have hgap₁ := (tendsto_atTop.1 (hm.const_mul_atTop hg₁)) (c * r)
    have herr : ∀ᶠ m in atTop, ∀ j,
        dist (F₀ (p n) m j) (B₀ (p n) j) < 1 / ((n : ℝ) + 1) ∧
        dist (F₁ (lo n) m j) (B₁ (lo n) j) < 1 / ((n : ℝ) + 1) ∧
        dist (F₁ (hi n) m j) (B₁ (hi n) j) < 1 / ((n : ℝ) + 1) := by
      apply Filter.eventually_all.2
      intro j
      exact ((Metric.tendsto_nhds.1 (hpoint₀ (p n) j) _ hε).and
        (Metric.tendsto_nhds.1 (hpoint₁ (lo n) j) _ hε)).and
        (Metric.tendsto_nhds.1 (hpoint₁ (hi n) j) _ hε) |>.mono
          (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
    filter_upwards [htime, hgap₀, hgap₁, herr] with m ht hg0 hg1 he
    refine ⟨?_, ?_, ?_, he⟩ <;> nlinarith
  -- One increasing diagonal works simultaneously for all twelve limits.
  obtain ⟨N, hNmono, hN⟩ := exists_strictMono_eventually _ hevent
  refine ⟨p, lo, hi, N, hNmono, fun n => (hN n).1, hp,
    fun n => (hbr n).2.2.1, fun n => (hbr n).2.2.2,
    hpconv, hloconv, hhiconv, fun n => ⟨(hN n).2.1, (hN n).2.2.1⟩, ?_, ?_, ?_⟩
  · intro j
    exact tendsto_of_diagonal_error _ _ _ (hside₀ p hp hpconv j)
      (fun n => ((hN n).2.2.2 j).1)
  · intro j
    exact tendsto_of_diagonal_error _ _ _
      (hside₁ lo (fun n => (hbr n).2.2.1) hloconv j)
      (fun n => ((hN n).2.2.2 j).2.1)
  · intro j
    exact tendsto_of_diagonal_error _ _ _
      (hside₁ hi (fun n => (hbr n).2.2.2) hhiconv j)
      (fun n => ((hN n).2.2.2 j).2.2)

end KPZErgodicity
