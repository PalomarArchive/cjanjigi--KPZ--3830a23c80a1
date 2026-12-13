module

public import KPZErgodicity.Main.Shape.GreenShapeUpperGeometry

@[expose] public section

namespace KPZErgodicity

open Set

/-- The exact quarter cuts retain the manuscript's endpoint rectangles and a
quarter of time between them (`aux638`). -/
theorem green_upper_cut_rectangles (n : ℕ+) (s x t y : ℝ) (hst : 1 < t - s) :
    let k : ℤ := ⌈4 * s⌉ + 1
    let l : ℤ := ⌊4 * t⌋ - 1
    s ∈ Set.Icc ((k - 2 : ℤ) / 4 : ℝ) ((k - 1 : ℤ) / 4 : ℝ) ∧
    t ∈ Set.Icc ((l + 1 : ℤ) / 4 : ℝ) ((l + 2 : ℤ) / 4 : ℝ) ∧
    x ∈ Set.Icc (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) ∧
    y ∈ Set.Icc (⌊y⌋ : ℝ) ((⌊y⌋ : ℝ) + 1) ∧
    (1 / 4 : ℝ) ≤ (l : ℝ) / 4 - (k : ℝ) / 4 := by
  -- The quarter-time rounding supplies the two time rectangles and gap.
  obtain ⟨_, _, _, _, hs, ht, hgap, _⟩ := green_upper_time_rounding n s t hst
  -- Integer flooring places both spatial endpoints in their unit cells.
  obtain ⟨_, _, hxCell, hyCell⟩ := green_upper_spatial_cells n x y
  exact ⟨hs, ht, hxCell, hyCell, hgap.2⟩

/-- The exact quarter-time and unit-space indices lie in one common polynomial
box, with endpoint centers kept at their sharper Gaussian cutoff (`aux0001`, `aux638`). -/
theorem green_exterior_upper_indices (C : ℝ) (hC : 0 < C) (D : ℕ)
    (hD : 4 * C + 3 < (D : ℝ)) (n : ℕ+)
    (s x t y : ℝ) (hs : |s| ≤ C * (n : ℝ)) (hx : |x| ≤ C * (n : ℝ))
    (ht : |t| ≤ C * (n : ℝ)) (hy : |y| ≤ C * (n : ℝ))
    (hst : 1 < t - s) :
    let k : ℤ := ⌈4 * s⌉ + 1
    let l : ℤ := ⌊4 * t⌋ - 1
    let m : ℤ := ⌊x⌋
    let m' : ℤ := ⌊y⌋
    k ∈ Set.Icc (-((D * (n : ℕ) : ℕ) : ℤ)) ((D * (n : ℕ) : ℕ) : ℤ) ∧
      l ∈ Set.Icc (-((D * (n : ℕ) : ℕ) : ℤ)) ((D * (n : ℕ) : ℕ) : ℤ) ∧
      m ∈ Set.Icc (-((D * (n : ℕ) : ℕ) : ℤ)) ((D * (n : ℕ) : ℕ) : ℤ) ∧
      m' ∈ Set.Icc (-((D * (n : ℕ) : ℕ) : ℤ)) ((D * (n : ℕ) : ℕ) : ℤ) ∧
    |(m : ℝ)| ≤ C * (n : ℝ) + 1 ∧ |(m' : ℝ)| ≤ C * (n : ℝ) + 1 := by
  dsimp only
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hC0 : 0 ≤ C := hC.le
  -- The inward quarter cuts and endpoint floors obey their elementary rounding bounds.
  obtain ⟨_, _, hsa, hbt, _, _, _, _⟩ := green_upper_time_rounding n s t hst
  have hk : |(↑(⌈4 * s⌉ + 1 : ℤ) : ℝ)| ≤ 4 * C * (n : ℝ) + 2 := by
    -- The left cut gives the lower and upper rounded bounds on k.
    have hs' := abs_le.mp hs
    have hsa' := hsa
    push_cast at hsa'
    have hsaLo := hsa'.1
    have hsaHi := hsa'.2
    rw [abs_le]
    push_cast
    constructor
    · nlinarith only [hsaLo, hs'.1]
    · nlinarith only [hsaHi, hs'.2]
  have hl : |(↑(⌊4 * t⌋ - 1 : ℤ) : ℝ)| ≤ 4 * C * (n : ℝ) + 2 := by
    -- The right cut gives the lower and upper rounded bounds on l.
    have ht' := abs_le.mp ht
    have hbt' := hbt
    push_cast at hbt'
    have hbtLo := hbt'.1
    have hbtHi := hbt'.2
    rw [abs_le]
    push_cast
    constructor
    · nlinarith only [hbtHi, ht'.1]
    · nlinarith only [hbtLo, ht'.2]
  have hm : |(⌊x⌋ : ℝ)| ≤ C * (n : ℝ) + 1 := by
    have hfloor1 := Int.floor_le x
    have hfloor2 := Int.lt_floor_add_one x
    have hx' := abs_le.mp hx
    rw [abs_le]
    constructor <;> linarith
  have hm' : |(⌊y⌋ : ℝ)| ≤ C * (n : ℝ) + 1 := by
    have hfloor1 := Int.floor_le y
    have hfloor2 := Int.lt_floor_add_one y
    have hy' := abs_le.mp hy
    rw [abs_le]
    constructor <;> linarith
  have hcommon (q : ℝ) (hq : |q| ≤ 4 * C * (n : ℝ) + 2) :
      |q| ≤ (4 * C + 3) * (n : ℝ) := by nlinarith [hC0, hn]
  have hcenter (q : ℝ) (hq : |q| ≤ C * (n : ℝ) + 1) :
      |q| ≤ (4 * C + 3) * (n : ℝ) := by nlinarith [hC0, hn]
  -- The single supplied radius controls all four rounded integer indices.
  have hscale : (4 * C + 3) * (n : ℝ) ≤ (D * (n : ℕ) : ℕ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right hD.le (by positivity)
  have hkr := (hcommon _ hk).trans hscale
  have hlr := (hcommon _ hl).trans hscale
  have hmr := (hcenter _ hm).trans hscale
  have hm'r := (hcenter _ hm').trans hscale
  have hkrI : (⌈4 * s⌉ + 1 : ℤ) ∈ Set.Icc (-((D * (n : ℕ) : ℕ) : ℤ))
      ((D * (n : ℕ) : ℕ) : ℤ) := by
    apply Set.mem_Icc.mpr
    constructor
    · exact_mod_cast (abs_le.mp hkr).1
    · exact_mod_cast (abs_le.mp hkr).2
  have hlrI : (⌊4 * t⌋ - 1 : ℤ) ∈ Set.Icc (-((D * (n : ℕ) : ℕ) : ℤ))
      ((D * (n : ℕ) : ℕ) : ℤ) := by
    apply Set.mem_Icc.mpr
    constructor
    · exact_mod_cast (abs_le.mp hlr).1
    · exact_mod_cast (abs_le.mp hlr).2
  have hmrI : (⌊x⌋ : ℤ) ∈ Set.Icc (-((D * (n : ℕ) : ℕ) : ℤ))
      ((D * (n : ℕ) : ℕ) : ℤ) := by
    apply Set.mem_Icc.mpr
    constructor
    · exact_mod_cast (abs_le.mp hmr).1
    · exact_mod_cast (abs_le.mp hmr).2
  have hm'rI : (⌊y⌋ : ℤ) ∈ Set.Icc (-((D * (n : ℕ) : ℕ) : ℤ))
      ((D * (n : ℕ) : ℕ) : ℤ) := by
    apply Set.mem_Icc.mpr
    constructor
    · exact_mod_cast (abs_le.mp hm'r).1
    · exact_mod_cast (abs_le.mp hm'r).2
  exact ⟨hkrI, hlrI, hmrI, hm'rI, hm, hm'⟩

/-- A point in one indexed exterior unit cell lies outside the closed square
of radius `M*n - 1` (`aux0001`). -/
private theorem green_upper_exterior_cells_outside (M : ℕ) (n : ℕ+)
    (ij : ℤ × ℤ) (hij : (M : ℝ) * (n : ℝ) <
      max |(ij.1 : ℝ)| |(ij.2 : ℝ)|) (u w : ℝ)
    (hu : u ∈ Set.Icc (ij.1 : ℝ) ((ij.1 : ℝ) + 1))
    (hw : w ∈ Set.Icc (ij.2 : ℝ) ((ij.2 : ℝ) + 1)) :
    (u, w) ∉ Set.Icc (-((M : ℝ) * (n : ℝ) - 1)) ((M : ℝ) * (n : ℝ) - 1) ×ˢ
      Set.Icc (-((M : ℝ) * (n : ℝ) - 1)) ((M : ℝ) * (n : ℝ) - 1) := by
  -- A strict max bound gives an exterior coordinate; the cell endpoint moves by at most one.
  intro hp
  have hcoord : (M : ℝ) * (n : ℝ) < |(ij.1 : ℝ)| ∨
      (M : ℝ) * (n : ℝ) < |(ij.2 : ℝ)| := by
    rcases lt_max_iff.mp hij with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hcoord with h | h
  · by_cases hi : 0 ≤ (ij.1 : ℝ)
    · have hi' : (ij.1 : ℝ) = |(ij.1 : ℝ)| := (abs_of_nonneg hi).symm
      have hpU := hp.1.2
      rw [← hi'] at h
      linarith [hu.1]
    · have hi' : (ij.1 : ℝ) ≤ 0 := le_of_not_ge hi
      have habs : |(ij.1 : ℝ)| = -(ij.1 : ℝ) := abs_of_nonpos hi'
      rw [habs] at h
      have hpL := hp.1.1
      linarith [hu.2]
  · by_cases hi : 0 ≤ (ij.2 : ℝ)
    · have hi' : (ij.2 : ℝ) = |(ij.2 : ℝ)| := (abs_of_nonneg hi).symm
      have hpU := hp.2.2
      rw [← hi'] at h
      linarith [hw.1]
    · have hi' : (ij.2 : ℝ) ≤ 0 := le_of_not_ge hi
      have habs : |(ij.2 : ℝ)| = -(ij.2 : ℝ) := abs_of_nonpos hi'
      rw [habs] at h
      have hpL := hp.2.1
      linarith [hw.2]

/-- The exact subtype-indexed exterior union from `green_shape_upper_transfer_ae` lies outside
the closed square of radius `M*n - 1` (`aux0001`). -/
theorem green_upper_exterior_union_outside (M : ℕ) (_hM : 0 < M) (n : ℕ+) :
    (⋃ ij : {ij : ℤ × ℤ // (M : ℝ) * (n : ℝ) <
        max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
      Set.Icc (ij.1.1 : ℝ) ((ij.1.1 : ℝ) + 1) ×ˢ
        Set.Icc (ij.1.2 : ℝ) ((ij.1.2 : ℝ) + 1)) ⊆
      (Set.Icc (-((M : ℝ) * (n : ℝ) - 1)) ((M : ℝ) * (n : ℝ) - 1) ×ˢ
        Set.Icc (-((M : ℝ) * (n : ℝ) - 1)) ((M : ℝ) * (n : ℝ) - 1))ᶜ := by
  intro p hp
  -- Unpack the exact exterior subtype and its product cell.
  obtain ⟨ij, hpij⟩ := Set.mem_iUnion.1 hp
  rcases hpij with ⟨hp₁, hp₂⟩
  -- The pointwise cell estimate excludes this point from the square.
  exact green_upper_exterior_cells_outside M n ij.1 ij.2 p.1 p.2 hp₁ hp₂

/-- The proposed exterior Gaussian exponent is bounded by the exact comparison
used by the upper transfer, including its `ENNReal` form (`aux0001`). -/
theorem green_upper_exterior_exponential_comparison (C : ℝ) (hC : 0 < C)
    (n : ℕ+) (s x t y a b : ℝ) (hs : |s| ≤ C * (n : ℝ))
    (ht : |t| ≤ C * (n : ℝ)) (hx : |x| ≤ C * (n : ℝ))
    (hy : |y| ≤ C * (n : ℝ)) (hst : 1 < t - s)
    (hcuts : s ≤ a ∧ a ≤ b ∧ b ≤ t) :
    Real.exp (-(2 * C ^ 2 + C + 1) * (n : ℝ) ^ 2) ≤
      Real.exp (-(y - x) ^ 2 / (2 * (t - s)) - (b - a) / 24) ∧
    ENNReal.ofReal (Real.exp (-(2 * C ^ 2 + C + 1) * (n : ℝ) ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-(y - x) ^ 2 / (2 * (t - s)) - (b - a) / 24)) := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hC0 : 0 ≤ C := hC.le
  have hd : 0 < t - s := by linarith
  have hdisp : |y - x| ≤ 2 * C * (n : ℝ) := by
    have hy' := abs_le.mp hy
    have hx' := abs_le.mp hx
    rw [abs_le]
    constructor <;> linarith
  have hdur : t - s ≤ 2 * C * (n : ℝ) := by
    have hs' := abs_le.mp hs
    have ht' := abs_le.mp ht
    linarith
  -- Both endpoint cuts compare the middle gap to the full duration.
  have hgap : b - a ≤ 2 * C * (n : ℝ) := by
    have hmiddle : b - a ≤ t - s := by linarith [hcuts.1, hcuts.2.1, hcuts.2.2]
    linarith
  have hquad : (y - x) ^ 2 / (2 * (t - s)) ≤ 2 * C ^ 2 * (n : ℝ) ^ 2 := by
    -- The endpoint box bounds the Gaussian displacement, and `t-s > 1` bounds its denominator below.
    have hnum : (y - x) ^ 2 ≤ 4 * C ^ 2 * (n : ℝ) ^ 2 := by
      have h := abs_le.mp hdisp
      nlinarith
    have hden : (2 : ℝ) ≤ 2 * (t - s) := by linarith
    calc
      _ ≤ (y - x) ^ 2 / 2 := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden
      _ ≤ 2 * C ^ 2 * (n : ℝ) ^ 2 := by nlinarith
  have hgap' : (b - a) / 24 ≤ C * (n : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 24)]
    nlinarith
  have hCn : C * (n : ℝ) ≤ C * (n : ℝ) ^ 2 := by nlinarith [hC0, hn]
  have hexp : -(2 * C ^ 2 + C + 1) * (n : ℝ) ^ 2 ≤
      -(y - x) ^ 2 / (2 * (t - s)) - (b - a) / 24 := by
    -- Add the Gaussian and cut-gap budgets, then apply exponential monotonicity.
    have hbig : 2 * C ^ 2 * (n : ℝ) ^ 2 + C * (n : ℝ) ≤
        (2 * C ^ 2 + C + 1) * (n : ℝ) ^ 2 := by
      nlinarith [hCn, sq_nonneg (n : ℝ)]
    have hsum := add_le_add hquad hgap'
    have hle := hsum.trans hbig
    convert neg_le_neg hle using 1 <;> ring
  exact ⟨Real.exp_le_exp.mpr hexp,
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp)⟩

end KPZErgodicity

end
