module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic

@[expose] public section

namespace PathLaws

open Set Filter
open scoped Topology

private noncomputable def ramp (a b : ℝ) (_hab : a < b) (u : ℝ) : ℝ :=
  max 0 (min 1 ((u - a) / (b - a)))

private lemma ramp_nonneg (a b : ℝ) (hab : a < b) (u : ℝ) : 0 ≤ ramp a b hab u := le_max_left _ _

private lemma ramp_le_one (a b : ℝ) (hab : a < b) (u : ℝ) : ramp a b hab u ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma ramp_zero {a b u : ℝ} (hab : a < b) (hu : u ≤ a) :
    ramp a b hab u = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu)
    (sub_nonneg.mpr hab.le))

private lemma ramp_one {a b u : ℝ} (hab : a < b) (hu : b ≤ u) :
    ramp a b hab u = 1 := by
  have hdiv : 1 ≤ (u - a) / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith only [hu])
  simp only [ramp, min_eq_left hdiv, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]

-- Blend adjacent knot values, with constant extensions before and after the grid.
private noncomputable def interpolate {s t : ℝ} :
    (k : ℕ) → (τ : Fin (k + 1) → ℝ) → StrictMono τ →
      (Fin (k + 1) → ℝ) → C(Icc s t, ℝ)
  | 0, _, _, v => ContinuousMap.const _ (v 0)
  | k + 1, τ, hτ, v =>
    let θ : C(Icc s t, ℝ) := ⟨fun u => ramp (τ 0) (τ 1) (hτ Fin.zero_lt_one) u.1, by
      unfold ramp
      fun_prop⟩
    (1 - θ) * ContinuousMap.const _ (v 0) +
      θ * interpolate k (fun i => τ i.succ) (hτ.comp Fin.strictMono_succ) (fun i => v i.succ)

private lemma interpolate_apply_succ {s t : ℝ} (k : ℕ)
    (τ v : Fin (k + 2) → ℝ) (hτ : StrictMono τ) (u : Icc s t) :
    interpolate (k + 1) τ hτ v u =
      (1 - ramp (τ 0) (τ 1) (hτ Fin.zero_lt_one) u.1) * v 0 +
      ramp (τ 0) (τ 1) (hτ Fin.zero_lt_one) u.1 *
        interpolate k (fun i => τ i.succ) (hτ.comp Fin.strictMono_succ)
          (fun i => v i.succ) u := rfl

private lemma continuous_interpolate {s t : ℝ} (k : ℕ) (τ : Fin (k + 1) → ℝ)
    (hτ : StrictMono τ) :
    Continuous (interpolate (s := s) (t := t) k τ hτ) := by
  induction k with
  | zero => exact ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous (fun p : (Fin 1 → ℝ) × Icc s t => p.1 0)
      fun_prop)
  | succ k ih =>
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (Fin (k + 2) → ℝ) × Icc s t =>
      (1 - ramp (τ 0) (τ 1) (hτ Fin.zero_lt_one) p.2.1) * p.1 0 +
        ramp (τ 0) (τ 1) (hτ Fin.zero_lt_one) p.2.1 *
          interpolate k (fun i => τ i.succ) (hτ.comp Fin.strictMono_succ) (fun i => p.1 i.succ) p.2)
    have ht : Continuous (fun v : Fin (k + 2) → ℝ =>
        interpolate (s := s) (t := t) k (fun i => τ i.succ)
          (hτ.comp Fin.strictMono_succ) (fun i => v i.succ)) :=
      (ih _ (hτ.comp Fin.strictMono_succ)).comp (by fun_prop)
    have he := (ht.comp continuous_fst).eval continuous_snd
    unfold ramp
    fun_prop

private lemma monotone_interpolate {s t : ℝ} (k : ℕ) (τ : Fin (k + 1) → ℝ) (hτ : StrictMono τ)
    (v w : Fin (k + 1) → ℝ) (hvw : v ≤ w) :
    ∀ u : Icc s t, interpolate k τ hτ v u ≤ interpolate k τ hτ w u := by
  induction k with
  | zero => intro u; exact hvw 0
  | succ k ih =>
    intro u
    rw [interpolate_apply_succ, interpolate_apply_succ]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hvw 0) (sub_nonneg.mpr (ramp_le_one _ _ _ _)))
      (mul_le_mul_of_nonneg_left (ih _ (hτ.comp Fin.strictMono_succ) _ _ (fun i => hvw i.succ) u)
        (ramp_nonneg _ _ _ _))

private lemma interpolate_left {s t : ℝ} (k : ℕ) (τ v : Fin (k + 1) → ℝ)
    (hτ : StrictMono τ) (u : Icc s t) (hu : u.1 ≤ τ 0) :
    interpolate k τ hτ v u = v 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [interpolate_apply_succ, ramp_zero (hτ Fin.zero_lt_one) hu]
    ring

private lemma abs_convex_sub_le {a b c θ ε : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ha : |a - c| ≤ ε) (hb : |b - c| ≤ ε) :
    |(1 - θ) * a + θ * b - c| ≤ ε := by
  have ha' : a ∈ Metric.closedBall c ε := ha
  have hb' : b ∈ Metric.closedBall c ε := hb
  exact (convex_closedBall c ε) ha' hb' (sub_nonneg.mpr hθ') hθ (by ring)

private lemma interpolate_error {s t : ℝ} (k : ℕ) (τ v : Fin (k + 1) → ℝ)
    (hτ : StrictMono τ) (d c ε : ℝ) (u : Icc s t)
    (hleft : τ 0 - u.1 ≤ d) (hright : u.1 - τ (Fin.last k) ≤ d)
    (hgap : ∀ i : Fin k, τ i.succ - τ i.castSucc ≤ d)
    (hv : ∀ i, |τ i - u.1| ≤ d → |v i - c| ≤ ε) :
    |interpolate k τ hτ v u - c| ≤ ε := by
  induction k with
  | zero =>
    apply hv 0
    refine abs_le.mpr ⟨?_, hleft⟩
    change u.1 - τ 0 ≤ d at hright
    linarith only [hright]
  | succ k ih =>
    by_cases hu : u.1 ≤ τ 0
    · rw [interpolate_left (k + 1) τ v hτ u hu]
      exact hv 0 (by rw [abs_of_nonneg (sub_nonneg.mpr hu)]; exact hleft)
    have hu0 : τ 0 < u.1 := lt_of_not_ge hu
    have h01 : τ 0 < τ 1 := hτ Fin.zero_lt_one
    by_cases hu1 : u.1 ≤ τ 1
    · rw [interpolate_apply_succ,
        interpolate_left k (fun i => τ i.succ) (fun i => v i.succ)
          (hτ.comp Fin.strictMono_succ) u hu1]
      apply abs_convex_sub_le (ramp_nonneg _ _ _ _) (ramp_le_one _ _ _ _)
      · apply hv 0
        rw [abs_of_nonpos (sub_nonpos.mpr hu0.le)]
        have hg := hgap (0 : Fin (k + 1))
        change τ 1 - τ 0 ≤ d at hg
        linarith only [hu1, hg]
      · apply hv 1
        rw [abs_of_nonneg (sub_nonneg.mpr hu1)]
        have hg := hgap (0 : Fin (k + 1))
        change τ 1 - τ 0 ≤ d at hg
        linarith only [hu0, hg]
    · rw [interpolate_apply_succ, ramp_one h01 (le_of_not_ge hu1)]
      simp only [sub_self, zero_mul, one_mul, zero_add]
      apply ih (fun i => τ i.succ) (fun i => v i.succ) (hτ.comp Fin.strictMono_succ)
      · have hg := hgap (0 : Fin (k + 1))
        change τ 1 - τ 0 ≤ d at hg
        change τ 1 - u.1 ≤ d
        linarith only [hu0, hg]
      · exact hright
      · intro i
        exact hgap i.succ
      · intro i hi
        exact hv i.succ hi

/-- The interpolation step for `prop:stochmon`: an interior dyadic midpoint grid
admits continuous, order preserving affine interpolation with the prescribed modulus bound. -/
theorem exists_interior_grid_interpolation {s t : ℝ} (h : s < t)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (τ : Fin k → Ioo s t) (L : (Fin k → ℝ) → C(Icc s t, ℝ)),
      StrictMono τ ∧ Continuous L ∧
      (∀ v w, v ≤ w → ∀ u, L v u ≤ L w u) ∧
      ∀ (X : C(Icc s t, ℝ)) (ε : ℝ), 0 ≤ ε →
        (∀ u v : Icc s t, dist u v ≤ δ → dist (X u) (X v) ≤ ε) →
        dist (L (fun i => X ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩)) X ≤ ε := by
  -- Choose a dyadic mesh smaller than the requested time scale.
  have hmesh : Tendsto (fun n : ℕ => (t - s) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n, hn⟩ := Filter.Eventually.exists (hmesh.eventually (gt_mem_nhds hδ))
  let k := 2 ^ n - 1
  have hk : k + 1 = 2 ^ n := Nat.sub_add_cancel (Nat.one_le_pow n 2 (by decide))
  let d : ℝ := (t - s) / (k + 1 : ℕ)
  have hden : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hd : 0 < d := div_pos (sub_pos.mpr h) hden
  have hdδ : d ≤ δ := by
    dsimp only [d]
    rw [hk, Nat.cast_pow, Nat.cast_ofNat]
    exact hn.le
  have hlength : ((k : ℝ) + 1) * d = t - s := by
    dsimp only [d]
    rw [Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel₀ _ (by positivity)
  -- Midpoints stay strictly inside the interval, including the first and last knots.
  let τ : Fin (k + 1) → Ioo s t := fun i =>
    ⟨s + ((i : ℝ) + 1 / 2) * d, by
      have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have hi' : (i : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
      constructor <;> nlinarith only [hi, hi', hd, hlength]⟩
  have hτ : StrictMono (fun i => (τ i).1) := by
    intro i j hij
    change s + ((i : ℝ) + 1 / 2) * d < s + ((j : ℝ) + 1 / 2) * d
    have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    nlinarith only [mul_pos (sub_pos.mpr hij') hd]
  refine ⟨k + 1, τ, interpolate k (fun i => (τ i).1) hτ, hτ,
    continuous_interpolate k _ hτ, monotone_interpolate k _ hτ, ?_⟩
  intro X ε hε hmod
  -- Only the neighbouring knots enter each affine segment.
  apply (ContinuousMap.dist_le hε).mpr
  intro u
  change |interpolate k (fun i => (τ i).1) hτ
    (fun i => X ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩) u - X u| ≤ ε
  apply interpolate_error k _ _ hτ d (X u) ε u
  · simp only [τ, Fin.val_zero, Nat.cast_zero]
    nlinarith only [u.2.1, hd]
  · change u.1 - (s + ((k : ℝ) + 1 / 2) * d) ≤ d
    nlinarith only [u.2.2, hlength, hd]
  · intro i
    simp only [τ, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    linarith only
  · intro i hi
    exact hmod _ u (hi.trans hdδ)

end PathLaws
