module

public import GreensCDRP.Polymer.PathLaw
public import PathLaws.Frozen.Assumptions.PathCentering
import Mathlib.Tactic

/-! Deterministic straight tubes and widened cells in the proof of `prop:KMG`
in arXiv:2208.11255v3, lines 1713–1745 and 1841–1846. -/

@[expose] public section

namespace GreensCDRP

open Set PathLaws

/-- The straight line in `prop:KMG` joining two prescribed heights on a
positive-length closed time interval (lines 1718–1719). -/
noncomputable def tubeLine {s v : ℝ} (_h : s < v) (y c : ℝ) : Path s v :=
  ⟨fun u => (v - u.1) / (v - s) * y + (u.1 - s) / (v - s) * c,
    by fun_prop⟩

private theorem tubeLine_left {s v : ℝ} (h : s < v) (y c : ℝ) :
    tubeLine h y c ⟨s, le_rfl, h.le⟩ = y := by
  change (v - s) / (v - s) * y + (s - s) / (v - s) * c = y
  rw [div_self (sub_pos.mpr h).ne']
  simp only [sub_self, zero_div, zero_mul, one_mul, add_zero]

private theorem tubeLine_right {s v : ℝ} (h : s < v) (y c : ℝ) :
    tubeLine h y c ⟨v, h.le, le_rfl⟩ = c := by
  change (v - v) / (v - s) * y + (v - s) / (v - s) * c = c
  rw [div_self (sub_pos.mpr h).ne']
  simp only [sub_self, zero_div, zero_mul, one_mul, zero_add]

private theorem cell_weights {a b u : ℝ} (h : a < b) (hu : u ∈ Icc a b) :
    0 ≤ (b - u) / (b - a) ∧ 0 ≤ (u - a) / (b - a) ∧
      (b - u) / (b - a) + (u - a) / (b - a) = 1 := by
  refine ⟨div_nonneg (sub_nonneg.mpr hu.2) (sub_pos.mpr h).le,
    div_nonneg (sub_nonneg.mpr hu.1) (sub_pos.mpr h).le, ?_⟩
  rw [← add_div]
  have heq : b - u + (u - a) = b - a := by ring
  rw [heq, div_self (sub_pos.mpr h).ne']

private theorem abs_convex_combination_lt {p q z w ε : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : p + q = 1)
    (hz : |z| < ε) (hw : |w| < ε) : |p * z + q * w| < ε := by
  calc
    |p * z + q * w| ≤ |p * z| + |q * w| := abs_add_le _ _
    _ = p * |z| + q * |w| := by rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
    _ ≤ p * max |z| |w| + q * max |z| |w| :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hq)
    _ = max |z| |w| := by rw [← add_mul, hsum, one_mul]
    _ < ε := max_lt hz hw

/-- Centered oscillation less than ε forces deviation less than ε from the
endpoint chord, as used in `prop:KMG` (lines 1713–1716 and 1733–1740). -/
theorem abs_sub_tubeLine_lt_of_centered_oscillation {a b ε : ℝ} (h : a < b)
    (X : Path a b)
    (hosc : ∀ p q : ↥(Icc a b), |centeredPath h X p - centeredPath h X q| < ε)
    (u : ↥(Icc a b)) :
    |X u - tubeLine h (X ⟨a, le_rfl, h.le⟩) (X ⟨b, h.le, le_rfl⟩) u| < ε := by
  -- The centered path is zero at the left endpoint of the cell.
  have hzero : centeredPath h X ⟨a, le_rfl, h.le⟩ = 0 := by
    change X ⟨a, le_rfl, h.le⟩ - tubeLine h
      (X ⟨a, le_rfl, h.le⟩) (X ⟨b, h.le, le_rfl⟩) ⟨a, le_rfl, h.le⟩ = 0
    rw [tubeLine_left, sub_self]
  have hdev := hosc u ⟨a, le_rfl, h.le⟩
  rw [hzero, sub_zero] at hdev
  exact hdev

/-- A cell whose endpoints belong to `[a,b]` stays in the widened interval
`(a-δ/4,b+δ/4)` under the centered oscillation test of `prop:KMG`
(lines 1731–1740 and Figure `fig:polypf3`, line 1827). This works for either
an initial or a terminal cell on the original clock. -/
theorem path_mem_widened_cell {v r a b δ ε : ℝ} (h : v < r)
    (X : Path v r) (hε : ε < δ / 4)
    (hleft : X ⟨v, le_rfl, h.le⟩ ∈ Icc a b)
    (hright : X ⟨r, h.le, le_rfl⟩ ∈ Icc a b)
    (hosc : ∀ p q : ↥(Icc v r), |centeredPath h X p - centeredPath h X q| < ε)
    (u : ↥(Icc v r)) : X u ∈ Ioo (a - δ / 4) (b + δ / 4) := by
  -- The chord stays in the interval containing both endpoints.
  obtain ⟨hp, hq, hsum⟩ := cell_weights h u.2
  have hlo : a ≤ tubeLine h (X ⟨v, le_rfl, h.le⟩) (X ⟨r, h.le, le_rfl⟩) u := by
    change a ≤ (r - u.1) / (r - v) * X ⟨v, le_rfl, h.le⟩ +
      (u.1 - v) / (r - v) * X ⟨r, h.le, le_rfl⟩
    calc
      a = (r - u.1) / (r - v) * a + (u.1 - v) / (r - v) * a := by
        rw [← add_mul, hsum, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hleft.1 hp)
        (mul_le_mul_of_nonneg_left hright.1 hq)
  have hhi : tubeLine h (X ⟨v, le_rfl, h.le⟩) (X ⟨r, h.le, le_rfl⟩) u ≤ b := by
    change (r - u.1) / (r - v) * X ⟨v, le_rfl, h.le⟩ +
      (u.1 - v) / (r - v) * X ⟨r, h.le, le_rfl⟩ ≤ b
    calc
      _ ≤ (r - u.1) / (r - v) * b + (u.1 - v) / (r - v) * b :=
        add_le_add (mul_le_mul_of_nonneg_left hleft.2 hp)
          (mul_le_mul_of_nonneg_left hright.2 hq)
      _ = b := by rw [← add_mul, hsum, one_mul]
  -- The centered deviation is smaller than the widening margin.
  have hdev := abs_lt.mp (abs_sub_tubeLine_lt_of_centered_oscillation h X hosc u)
  constructor <;> linarith only [hlo, hhi, hdev.1, hdev.2, hε]

private theorem exists_grid_cell {m : ℕ} (τ : Fin (m + 2) → ℝ) (hτ : Monotone τ)
    {u : ℝ} (hlo : τ 0 ≤ u) (hhi : u ≤ τ (Fin.last (m + 1))) :
    ∃ j : Fin (m + 1), τ j.castSucc ≤ u ∧ u ≤ τ j.succ := by
  have hcover : ∀ k : Fin (m + 2), u ≤ τ k →
      ∃ j : Fin (m + 1), τ j.castSucc ≤ u ∧ u ≤ τ j.succ := by
    intro k
    induction k using Fin.induction with
    | zero =>
      intro hu
      refine ⟨0, hlo, hu.trans (hτ ?_)⟩
      exact Fin.zero_le _
    | succ j ih =>
      intro hu
      by_cases hj : u ≤ τ j.castSucc
      · exact ih hj
      · exact ⟨j, (not_le.mp hj).le, hu⟩
  exact hcover _ hhi

private theorem tubeLine_chord {s v : ℝ} (h : s < v) (y c : ℝ)
    (a b u : ↥(Icc s v)) (hab : a.1 < b.1) :
    (b.1 - u.1) / (b.1 - a.1) * tubeLine h y c a +
      (u.1 - a.1) / (b.1 - a.1) * tubeLine h y c b = tubeLine h y c u := by
  change (b.1 - u.1) / (b.1 - a.1) *
      ((v - a.1) / (v - s) * y + (a.1 - s) / (v - s) * c) +
    (u.1 - a.1) / (b.1 - a.1) *
      ((v - b.1) / (v - s) * y + (b.1 - s) / (v - s) * c) =
    (v - u.1) / (v - s) * y + (u.1 - s) / (v - s) * c
  field_simp [(sub_pos.mpr h).ne', (sub_pos.mpr hab).ne']
  ring

/-- Narrow grid values and centered oscillation on every cell imply inclusion
in the straight tube of radius `2ε` in `prop:KMG` (lines 1731–1740 and
Figure `fig:polypf2`, line 1788). Here the grid ends at the expansion time,
so the final terminal-set constraint is separate. -/
theorem path_mem_straight_tube_of_grid {s v ε y c : ℝ} {m : ℕ} (h : s < v)
    (X : Path s v) (τ : Fin (m + 2) → ↥(Icc s v)) (hτ : StrictMono τ)
    (hs : (τ 0).1 = s) (hv : (τ (Fin.last (m + 1))).1 = v)
    (hgrid : ∀ j, |X (τ j) - tubeLine h y c (τ j)| < ε)
    (hosc : ∀ j : Fin (m + 1),
      ∀ p q : ↥(Icc (τ j.castSucc).1 (τ j.succ).1),
        |centeredPath (show (τ j.castSucc).1 < (τ j.succ).1 from
            hτ Fin.castSucc_lt_succ)
            (restrictPath (τ j.castSucc).2.1 (τ j.succ).2.2 X) p -
          centeredPath (show (τ j.castSucc).1 < (τ j.succ).1 from
            hτ Fin.castSucc_lt_succ)
            (restrictPath (τ j.castSucc).2.1 (τ j.succ).2.2 X) q| < ε)
    (u : ↥(Icc s v)) : |X u - tubeLine h y c u| < 2 * ε := by
  -- Locate the cell containing the requested time.
  obtain ⟨j, hj⟩ := exists_grid_cell (fun j => (τ j).1)
    (fun _ _ hij => hτ.monotone hij)
    (show (τ 0).1 ≤ u.1 by rw [hs]; exact u.2.1)
    (show u.1 ≤ (τ (Fin.last (m + 1))).1 by rw [hv]; exact u.2.2)
  let a := τ j.castSucc
  let b := τ j.succ
  have hab : a.1 < b.1 := hτ Fin.castSucc_lt_succ
  let U : Path a.1 b.1 := restrictPath a.2.1 b.2.2 X
  let w : ↥(Icc a.1 b.1) := ⟨u.1, hj⟩
  -- The deviation from the cell's endpoint chord is below ε.
  have hdev := abs_sub_tubeLine_lt_of_centered_oscillation hab U (hosc j) w
  have hdev' : |X u - ((b.1 - u.1) / (b.1 - a.1) * X a +
      (u.1 - a.1) / (b.1 - a.1) * X b)| < ε := hdev
  -- Interpolate the two narrow endpoint errors along the reference line.
  obtain ⟨hp, hq, hsum⟩ := cell_weights hab hj
  have herr := abs_convex_combination_lt hp hq hsum (hgrid j.castSucc) (hgrid j.succ)
  have hline := tubeLine_chord h y c a b u hab
  have herr' : |((b.1 - u.1) / (b.1 - a.1) * X a +
      (u.1 - a.1) / (b.1 - a.1) * X b) - tubeLine h y c u| < ε := by
    rw [← hline]
    convert herr using 1
    congr 1
    ring
  -- Add the centered deviation and the interpolated grid error.
  calc
    |X u - tubeLine h y c u| ≤
        |X u - ((b.1 - u.1) / (b.1 - a.1) * X a +
          (u.1 - a.1) / (b.1 - a.1) * X b)| +
        |((b.1 - u.1) / (b.1 - a.1) * X a +
          (u.1 - a.1) / (b.1 - a.1) * X b) - tubeLine h y c u| :=
      abs_sub_le _ _ _
    _ < 2 * ε := by linarith only [hdev', herr']

/-- Straight tubes of radius `2ε` with the paper's endpoint gaps `8ε` are
strictly ordered throughout their interval, as in `prop:KMG`
(lines 1841–1842). The endpoints may be in either time direction. -/
theorem straight_tubes_strictMono {s v ε : ℝ} {n : ℕ} (h : s < v)
    (hε : 0 < ε) (X : Fin n → Path s v) (y c : Fin n → ℝ)
    (hy : ∀ i j, i < j → y i + 8 * ε < y j)
    (hc : ∀ i j, i < j → c i + 8 * ε < c j)
    (htube : ∀ i u, |X i u - tubeLine h (y i) (c i) u| < 2 * ε)
    (u : ↥(Icc s v)) : StrictMono (fun i => X i u) := by
  intro i j hij
  -- Convex interpolation preserves the gap between the two center lines.
  obtain ⟨hp, hq, hsum⟩ := cell_weights h u.2
  have hgap : 8 * ε ≤ tubeLine h (y j) (c j) u - tubeLine h (y i) (c i) u := by
    have hleft := mul_le_mul_of_nonneg_left (hy i j hij).le hp
    have hright := mul_le_mul_of_nonneg_left (hc i j hij).le hq
    have hscale : (v - u.1) / (v - s) * (8 * ε) +
        (u.1 - s) / (v - s) * (8 * ε) = 8 * ε := by
      rw [← add_mul, hsum, one_mul]
    change 8 * ε ≤ (v - u.1) / (v - s) * y j + (u.1 - s) / (v - s) * c j -
      ((v - u.1) / (v - s) * y i + (u.1 - s) / (v - s) * c i)
    linarith only [hleft, hright, hscale]
  -- The two tube radii consume less than the available gap.
  have hi := abs_lt.mp (htube i u)
  have hj := abs_lt.mp (htube j u)
  linarith only [hgap, hi.2, hj.1, hε]

/-- Widening separated endpoint intervals by `δ/4` preserves their strict
order, as in the final-cell argument of `prop:KMG` (line 1841). -/
theorem widened_cells_strictMono {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a b z : Fin n → ℝ) (hsep : ∀ i j, i < j → b i + δ ≤ a j)
    (hz : ∀ i, z i ∈ Ioo (a i - δ / 4) (b i + δ / 4)) : StrictMono z := by
  intro i j hij
  have hgap := hsep i j hij
  have hi := (hz i).2
  have hj := (hz j).1
  linarith only [hgap, hi, hj, hδ]

/-- The deterministic ordered-tube inclusion in `prop:KMG` (lines 1731–1740
and 1841–1846). The grid runs from `s` to the expansion time `v = u_{m-1}`.
Narrow constraints stop there; at `r = u_m` only membership in `B i` is
required. Centered oscillation is retained on every cell, including `[v,r]`.
The conclusions give the straight tubes, widened last cells, terminal
membership, and strict order on the entire closed interval. -/
theorem ordered_tube_inclusion {s v r ε δ : ℝ} {m n : ℕ}
    (hsv : s < v) (hvr : v < r) (hε : 0 < ε) (hεδ : ε < δ / 4)
    (X : Fin n → Path s r) (y a b : Fin n → ℝ) (B : Fin n → Set ℝ)
    (hB : ∀ i, B i ⊆ Icc (a i) (b i))
    (hwidth : ∀ i, 8 * ε < b i - a i)
    (hsep : ∀ i j, i < j → b i + δ ≤ a j)
    (hy : ∀ i j, i < j → y i + 8 * ε < y j)
    (τ : Fin (m + 2) → ↥(Icc s v)) (hτ : StrictMono τ)
    (hs : (τ 0).1 = s) (hv : (τ (Fin.last (m + 1))).1 = v)
    (hpin : ∀ i, X i ⟨s, le_rfl, (hsv.trans hvr).le⟩ = y i)
    (hgrid : ∀ i j, j ≠ 0 →
      |restrictPath le_rfl hvr.le (X i) (τ j) -
        tubeLine hsv (y i) ((a i + b i) / 2) (τ j)| < ε)
    (hosc : ∀ i (j : Fin (m + 1)),
      ∀ p q : ↥(Icc (τ j.castSucc).1 (τ j.succ).1),
        |centeredPath (show (τ j.castSucc).1 < (τ j.succ).1 from
            hτ Fin.castSucc_lt_succ)
            (restrictPath (τ j.castSucc).2.1 (τ j.succ).2.2
              (restrictPath le_rfl hvr.le (X i))) p -
          centeredPath (show (τ j.castSucc).1 < (τ j.succ).1 from
            hτ Fin.castSucc_lt_succ)
            (restrictPath (τ j.castSucc).2.1 (τ j.succ).2.2
              (restrictPath le_rfl hvr.le (X i))) q| < ε)
    (hfinal : ∀ i, ∀ p q : ↥(Icc v r),
      |centeredPath hvr (restrictPath hsv.le le_rfl (X i)) p -
        centeredPath hvr (restrictPath hsv.le le_rfl (X i)) q| < ε)
    (hend : ∀ i, X i ⟨r, (hsv.trans hvr).le, le_rfl⟩ ∈ B i) :
    (∀ i (u : ↥(Icc s v)),
      |restrictPath le_rfl hvr.le (X i) u -
        tubeLine hsv (y i) ((a i + b i) / 2) u| < 2 * ε) ∧
    (∀ i (u : ↥(Icc v r)),
      restrictPath hsv.le le_rfl (X i) u ∈ Ioo (a i - δ / 4) (b i + δ / 4)) ∧
    (∀ i, X i ⟨r, (hsv.trans hvr).le, le_rfl⟩ ∈ B i) ∧
    (∀ u : ↥(Icc s r), StrictMono (fun i => X i u)) := by
  let c : Fin n → ℝ := fun i => (a i + b i) / 2
  let Y : Fin n → Path s v := fun i => restrictPath le_rfl hvr.le (X i)
  -- The initial pin supplies the missing narrow grid condition at time s.
  have hgrid_all (i : Fin n) (j : Fin (m + 2)) :
      |Y i (τ j) - tubeLine hsv (y i) (c i) (τ j)| < ε := by
    by_cases hj : j = 0
    · subst j
      have hτs : τ 0 = ⟨s, le_rfl, hsv.le⟩ := Subtype.ext hs
      rw [hτs, tubeLine_left]
      have hstart : Y i ⟨s, le_rfl, hsv.le⟩ = y i := hpin i
      rw [hstart, sub_self, abs_zero]
      exact hε
    · exact hgrid i j hj
  -- Apply the cell-by-cell interpolation argument up to u_{m-1}.
  have htube (i : Fin n) (u : ↥(Icc s v)) :
      |Y i u - tubeLine hsv (y i) (c i) u| < 2 * ε :=
    path_mem_straight_tube_of_grid hsv (Y i) τ hτ hs hv (hgrid_all i) (hosc i) u
  -- The last narrow grid value belongs to the endpoint interval.
  have hτv : τ (Fin.last (m + 1)) = ⟨v, hsv.le, le_rfl⟩ := Subtype.ext hv
  have hnear (i : Fin n) : |X i ⟨v, hsv.le, hvr.le⟩ - c i| < ε := by
    have hvgrid := hgrid_all i (Fin.last (m + 1))
    rw [hτv, tubeLine_right] at hvgrid
    exact hvgrid
  have hstart_interval (i : Fin n) : X i ⟨v, hsv.le, hvr.le⟩ ∈ Icc (a i) (b i) := by
    have hi := abs_lt.mp (hnear i)
    have hw := hwidth i
    dsimp only [c] at hi
    constructor <;> linarith only [hi.1, hi.2, hw, hε]
  -- The final chord stays in [a_i,b_i]; its centered error fits in the widening.
  have hwide (i : Fin n) (u : ↥(Icc v r)) :
      restrictPath hsv.le le_rfl (X i) u ∈ Ioo (a i - δ / 4) (b i + δ / 4) :=
    path_mem_widened_cell hvr (restrictPath hsv.le le_rfl (X i)) hεδ
      (hstart_interval i) (hB i (hend i)) (hfinal i) u
  -- Separation and widths give the required gaps between the center lines.
  have hδ : 0 < δ := by linarith only [hε, hεδ]
  have hc (i j : Fin n) (hij : i < j) : c i + 8 * ε < c j := by
    have hi := hwidth i
    have hj := hwidth j
    have hgap := hsep i j hij
    dsimp only [c]
    linarith only [hi, hj, hgap, hδ]
  -- Disjoint straight tubes and disjoint widened cells cover the whole interval.
  refine ⟨htube, hwide, hend, ?_⟩
  intro u
  by_cases hu : u.1 ≤ v
  · exact straight_tubes_strictMono hsv hε Y y c hy hc htube ⟨u.1, u.2.1, hu⟩
  · exact widened_cells_strictMono hδ a b (fun i => X i u) hsep
      (fun i => hwide i ⟨u.1, (not_le.mp hu).le, u.2.2⟩)

end GreensCDRP

end
