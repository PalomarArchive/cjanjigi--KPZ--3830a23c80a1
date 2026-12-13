module

public import KPZErgodicity.Frozen.Main.GreenGrid.GreenGridNoAccumulation
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenGridPolynomialCount
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic

@[expose] public section

namespace KPZErgodicity

open Set Filter Topology

/-- The time mesh in the lower-bound step of `thm:Z-cont`, `Z-cont2`. -/
def greenLowerTimeMesh (n : ℕ+) : Set ℝ :=
  Set.range fun k : ℤ => (k : ℝ) / (n : ℝ) ^ 2

/-- The spatial mesh in the lower-bound step of `thm:Z-cont`, `Z-cont2`. -/
def greenLowerSpaceMesh (n : ℕ+) : Set ℝ :=
  Set.range fun k : ℤ => (k : ℝ) / (n : ℝ)

/-- The quarter-time mesh in the upper-bound step of `thm:Z-cont`, `Z-cont2`. -/
def greenUpperTimeMesh : ℕ+ → Set ℝ :=
  fun _ => Set.range fun k : ℤ => (k : ℝ) / 4

/-- The integer spatial mesh in the upper-bound step of `thm:Z-cont`, `Z-cont2`. -/
def greenUpperSpaceMesh : ℕ+ → Set ℝ :=
  fun _ => Set.range fun k : ℤ => (k : ℝ) / 1

private theorem lattice_no_accumulation {a : ℝ} (ha : 0 < a) :
    green_grid_no_accumulation (Set.range fun k : ℤ => (k : ℝ) / a) := by
  -- Scaling the closed, discrete integer lattice preserves both properties.
  have he : Topology.IsClosedEmbedding (fun k : ℤ => (k : ℝ) / a) :=
    ((Homeomorph.mulRight₀ a⁻¹ (inv_ne_zero ha.ne')).isClosedEmbedding.comp
      Int.isClosedEmbedding_coe_real)
  have hd := isClosed_and_discrete_iff.mp
    ⟨he.isClosed_range, he.isEmbedding.isDiscrete_range⟩
  intro x
  simpa only [AccPt, not_neBot, disjoint_iff] using hd x

/-- Neither lower-bound mesh accumulates (`thm:Z-cont`, Step 1). -/
theorem green_lower_mesh_no_accumulation (n : ℕ+) :
    green_grid_no_accumulation (greenLowerTimeMesh n) ∧
      green_grid_no_accumulation (greenLowerSpaceMesh n) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  exact ⟨lattice_no_accumulation (sq_pos_of_pos hn), lattice_no_accumulation hn⟩

/-- Neither upper-bound mesh accumulates (`thm:Z-cont`, Step 2). -/
theorem green_upper_mesh_no_accumulation (n : ℕ+) :
    green_grid_no_accumulation (greenUpperTimeMesh n) ∧
      green_grid_no_accumulation (greenUpperSpaceMesh n) := by
  exact ⟨lattice_no_accumulation (by norm_num), lattice_no_accumulation (by norm_num)⟩

private theorem lattice_box_count {a R : ℝ} (ha : 0 < a) (M : ℕ)
    (hM : a * R ≤ (M : ℝ)) :
    ((Set.range fun k : ℤ => (k : ℝ) / a) ∩ Set.Icc (-R) R).encard ≤
      (2 * M + 1 : ℕ) := by
  -- A bounded lattice point has an integer coordinate between -M and M.
  have hsub : (Set.range fun k : ℤ => (k : ℝ) / a) ∩ Set.Icc (-R) R ⊆
      (fun k : ℤ => (k : ℝ) / a) '' Set.Icc (-(M : ℤ)) (M : ℤ) := by
    rintro x ⟨⟨k, rfl⟩, hx⟩
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · have hk := (le_div_iff₀ ha).mp hx.1
      have : -(M : ℝ) ≤ (k : ℝ) := by nlinarith only [hk, hM]
      exact_mod_cast this
    · have hk := (div_le_iff₀ ha).mp hx.2
      have : (k : ℝ) ≤ (M : ℝ) := by nlinarith only [hk, hM]
      exact_mod_cast this
  have hcard : (Set.Icc (-(M : ℤ)) (M : ℤ)).encard = (2 * M + 1 : ℕ) := by
    rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Int.card_Icc]
    congr 1
    omega
  exact (Set.encard_mono hsub).trans ((Set.encard_image_le _ _).trans_eq hcard)

private theorem lattice_box_polynomial {a R : ℝ} (ha : 0 < a) (B d : ℕ)
    (n : ℕ+) (hM : a * R ≤ (B * (n : ℕ) ^ d : ℕ)) :
    ((Set.range fun k : ℤ => (k : ℝ) / a) ∩ Set.Icc (-R) R).encard ≤
      ((2 * B + 1) * (n : ℕ) ^ d : ℕ) := by
  apply (lattice_box_count ha (B * (n : ℕ) ^ d) hM).trans
  have hn : 1 ≤ (n : ℕ) ^ d := Nat.one_le_pow d _ n.pos
  exact_mod_cast (show 2 * (B * (n : ℕ) ^ d) + 1 ≤
    (2 * B + 1) * (n : ℕ) ^ d by nlinarith only [hn])

private theorem rounded_radius_le (C : ℝ) (n : ℕ+) :
    greenRoundedRadius C n ≤ ((⌈|C|⌉₊ + 3 : ℕ) : ℝ) * (n : ℝ) := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hC : C ≤ (⌈|C|⌉₊ : ℝ) := (le_abs_self C).trans (Nat.le_ceil _)
  dsimp [greenRoundedRadius]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (n : ℝ)), hn]

private theorem triples_count_le {S T V : ℕ+ → Set ℝ} {C δ : ℝ} {n : ℕ+}
    {A B D : ℕ}
    (hS : (S n ∩ Set.Icc (-greenRoundedRadius C n) (greenRoundedRadius C n)).encard ≤ A)
    (hT : (T n ∩ Set.Icc (-greenRoundedRadius C n) (greenRoundedRadius C n)).encard ≤ B)
    (hV : (V n ∩ Set.Icc (-greenRoundedRadius C n) (greenRoundedRadius C n)).encard ≤ D) :
    greenGridCount S T V C δ n ≤ (A * B * D : ℕ) := by
  -- Forgetting the gap embeds the approved triples into the three coordinate boxes.
  have hsub : greenGridTriples S T V C δ n ⊆
      (S n ∩ Set.Icc (-greenRoundedRadius C n) (greenRoundedRadius C n)) ×ˢ
      ((T n ∩ Set.Icc (-greenRoundedRadius C n) (greenRoundedRadius C n)) ×ˢ
      (V n ∩ Set.Icc (-greenRoundedRadius C n) (greenRoundedRadius C n))) := by
    intro p hp
    exact ⟨⟨hp.1, hp.2.2.2.1.2.1⟩, ⟨hp.2.1, hp.2.2.2.1.2.2.1⟩,
      ⟨hp.2.2.1, hp.2.2.2.1.2.2.2.1⟩⟩
  unfold greenGridCount
  refine (Set.encard_mono hsub).trans ?_
  rw [Set.encard_prod, Set.encard_prod]
  convert mul_le_mul' hS (mul_le_mul' hT hV) using 1
  push_cast
  ring

/-- The lower time and space boxes have orders three and two (`Z-cont2`, Step 1). -/
theorem green_lower_mesh_box_counts (C : ℝ) (n : ℕ+) :
    (greenLowerTimeMesh n ∩ Set.Icc (-greenRoundedRadius C n) (greenRoundedRadius C n)).encard ≤
      ((2 * (⌈|C|⌉₊ + 3) + 1) * (n : ℕ) ^ 3 : ℕ) ∧
    (greenLowerSpaceMesh n ∩ Set.Icc (-greenRoundedRadius C n) (greenRoundedRadius C n)).encard ≤
      ((2 * (⌈|C|⌉₊ + 3) + 1) * (n : ℕ) ^ 2 : ℕ) := by
  let B := ⌈|C|⌉₊ + 3
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hR := rounded_radius_le C n
  have ht : ((greenLowerTimeMesh n) ∩
      Set.Icc (-greenRoundedRadius C n) (greenRoundedRadius C n)).encard ≤
      ((2 * B + 1) * (n : ℕ) ^ 3 : ℕ) := by
    apply lattice_box_polynomial (sq_pos_of_pos hn) B 3 n
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hR (sq_nonneg (n : ℝ))]
  have hx : ((greenLowerSpaceMesh n) ∩
      Set.Icc (-greenRoundedRadius C n) (greenRoundedRadius C n)).encard ≤
      ((2 * B + 1) * (n : ℕ) ^ 2 : ℕ) := by
    apply lattice_box_polynomial hn B 2 n
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hR hn.le]
  exact ⟨ht, hx⟩

/-- Explicit order-eight triple count, including the padded radius, in `Z-cont2`, Step 1. -/
theorem green_lower_mesh_count (C δ : ℝ) (n : ℕ+) :
    greenGridCount greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh C δ n ≤
      ((2 * (⌈|C|⌉₊ + 3) + 1) ^ 3 * (n : ℕ) ^ 8 : ℕ) := by
  obtain ⟨ht, hx⟩ := green_lower_mesh_box_counts C n
  convert triples_count_le (δ := δ) ht ht hx using 1
  push_cast
  ring

/-- The lower-bound meshes satisfy the frozen polynomial hypothesis (`Z-cont2`, Step 1). -/
theorem green_lower_mesh_polynomial_count (C δ : ℝ) :
    green_grid_polynomial_count greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh C δ := by
  refine ⟨(2 * (⌈|C|⌉₊ + 3) + 1) ^ 3, 8, by positivity, ?_⟩
  exact green_lower_mesh_count C δ

/-- The lower triple set is finite for every fixed scale (`Z-cont2`, Step 1). -/
theorem green_lower_mesh_finite (C δ : ℝ) (n : ℕ+) :
    (greenGridTriples greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh C δ n).Finite :=
  Set.finite_of_encard_le_coe (green_lower_mesh_count C δ n)

/-- Explicit cubic count for the fixed meshes in `Z-cont2`, Step 2. -/
theorem green_upper_mesh_count (C δ : ℝ) (n : ℕ+) :
    greenGridCount greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C δ n ≤
      ((8 * (⌈|C|⌉₊ + 3) + 1) ^ 2 * (2 * (⌈|C|⌉₊ + 3) + 1) *
        (n : ℕ) ^ 3 : ℕ) := by
  let B := ⌈|C|⌉₊ + 3
  have hR := rounded_radius_le C n
  have ht : ((greenUpperTimeMesh n) ∩
      Set.Icc (-greenRoundedRadius C n) (greenRoundedRadius C n)).encard ≤
      ((2 * (4 * B) + 1) * (n : ℕ) ^ 1 : ℕ) := by
    apply lattice_box_polynomial (by norm_num : (0 : ℝ) < 4) (4 * B) 1 n
    push_cast
    nlinarith only [hR]
  have hx : ((greenUpperSpaceMesh n) ∩
      Set.Icc (-greenRoundedRadius C n) (greenRoundedRadius C n)).encard ≤
      ((2 * B + 1) * (n : ℕ) ^ 1 : ℕ) := by
    apply lattice_box_polynomial (by norm_num : (0 : ℝ) < 1) B 1 n
    simpa only [one_mul, pow_one, Nat.cast_mul] using hR
  convert triples_count_le (δ := δ) ht ht hx using 1
  dsimp [B]
  push_cast
  ring

/-- The upper-bound meshes satisfy the frozen polynomial hypothesis (`Z-cont2`, Step 2). -/
theorem green_upper_mesh_polynomial_count (C δ : ℝ) :
    green_grid_polynomial_count greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C δ := by
  refine ⟨(8 * (⌈|C|⌉₊ + 3) + 1) ^ 2 * (2 * (⌈|C|⌉₊ + 3) + 1),
    3, by positivity, ?_⟩
  exact green_upper_mesh_count C δ

/-- The upper triple set is finite for every fixed scale (`Z-cont2`, Step 2). -/
theorem green_upper_mesh_finite (C δ : ℝ) (n : ℕ+) :
    (greenGridTriples greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C δ n).Finite :=
  Set.finite_of_encard_le_coe (green_upper_mesh_count C δ n)

private theorem inward_gaps {a : ℝ} (ha : 0 < a) (s t : ℝ) :
    ((↑(⌈a * s⌉ + 1 : ℤ) / a) - s) ∈ Set.Icc (1 / a) (2 / a) ∧
      (t - (↑(⌊a * t⌋ - 1 : ℤ) / a)) ∈ Set.Icc (1 / a) (2 / a) := by
  -- The two deliberately inward shifts add one full mesh step.
  have hs := Int.le_ceil (a * s)
  have hs' := (Int.ceil_lt_add_one (a * s)).le
  have ht := Int.floor_le (a * t)
  have ht' := (Int.lt_floor_add_one (a * t)).le
  have hleft : a * (↑(⌈a * s⌉ + 1 : ℤ) / a - s) = ↑⌈a * s⌉ + 1 - a * s := by
    push_cast
    field_simp
  have hright : a * (t - ↑(⌊a * t⌋ - 1 : ℤ) / a) = a * t - ↑⌊a * t⌋ + 1 := by
    push_cast
    field_simp
    ring
  have h1 : a * (1 / a) = 1 := by field_simp
  have h2 : a * (2 / a) = 2 := by field_simp
  constructor <;> constructor <;> apply (mul_le_mul_iff_right₀ ha).mp
  · rw [h1, hleft]; linarith only [hs]
  · rw [hleft, h2]; linarith only [hs']
  · rw [h1, hright]; linarith only [ht]
  · rw [hright, h2]; linarith only [ht']

private theorem floor_cell {a : ℝ} (ha : 0 < a) (x : ℝ) :
    x ∈ Set.Icc (↑⌊a * x⌋ / a) (↑⌊a * x⌋ / a + 1 / a) := by
  have hlo := Int.floor_le (a * x)
  have hhi := (Int.lt_floor_add_one (a * x)).le
  constructor
  · exact (div_le_iff₀ ha).mpr (by linarith only [hlo])
  · rw [← add_div, le_div_iff₀ ha]
    linarith only [hhi]

/-- The printed lower time choices and their two short gaps (`Z-cont2`, Step 1). -/
theorem green_lower_time_rounding (n : ℕ+) (s t : ℝ)
    (hst : 1 < t - s) (hn8 : (8 : ℝ) ≤ (n : ℝ) ^ 2) :
    let s' := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let t' := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    s' ∈ greenLowerTimeMesh n ∧ t' ∈ greenLowerTimeMesh n ∧
      s' - s ∈ Set.Icc (1 / (n : ℝ) ^ 2) (2 / (n : ℝ) ^ 2) ∧
      t - t' ∈ Set.Icc (1 / (n : ℝ) ^ 2) (2 / (n : ℝ) ^ 2) ∧
      green_grid_gap (1 / 2) s' t' ∧ t' - s' ≤ t - s := by
  dsimp only
  have ha : 0 < (n : ℝ) ^ 2 := by positivity
  obtain ⟨hs, ht⟩ := inward_gaps ha s t
  have hsmall : 2 / (n : ℝ) ^ 2 ≤ 1 / 4 := (div_le_iff₀ ha).mpr (by linarith)
  refine ⟨⟨⌈(n : ℝ) ^ 2 * s⌉ + 1, rfl⟩, ⟨⌊(n : ℝ) ^ 2 * t⌋ - 1, rfl⟩,
    hs, ht, ⟨by norm_num, ?_⟩, ?_⟩
  · linarith only [hs.2, ht.2, hsmall, hst]
  · have hp : 0 < 1 / (n : ℝ) ^ 2 := by positivity
    linarith only [hs.1, ht.1, hp]

/-- The printed spatial cells contain both endpoints used in `aux569`. -/
theorem green_lower_spatial_cells (n : ℕ+) (x y : ℝ) :
    let x' := (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ)
    let y' := (⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ)
    x' ∈ greenLowerSpaceMesh n ∧ y' ∈ greenLowerSpaceMesh n ∧
      x ∈ Set.Icc x' (x' + 1 / (n : ℝ)) ∧
      y ∈ Set.Icc y' (y' + 1 / (n : ℝ)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  exact ⟨⟨⌊(n : ℝ) * x⌋, rfl⟩, ⟨⌊(n : ℝ) * y⌋, rfl⟩,
    floor_cell hn x, floor_cell hn y⟩

/-- The printed upper time choices retain a middle gap of at least one quarter (`aux638`). -/
theorem green_upper_time_rounding (n : ℕ+) (s t : ℝ) (hst : 1 < t - s) :
    let k := ⌈4 * s⌉ + 1
    let l := ⌊4 * t⌋ - 1
    (k : ℝ) / 4 ∈ greenUpperTimeMesh n ∧ (l : ℝ) / 4 ∈ greenUpperTimeMesh n ∧
      (k : ℝ) / 4 - s ∈ Set.Icc (1 / 4) (1 / 2) ∧
      t - (l : ℝ) / 4 ∈ Set.Icc (1 / 4) (1 / 2) ∧
      s ∈ Set.Icc ((k - 2 : ℤ) / 4 : ℝ) ((k - 1 : ℤ) / 4 : ℝ) ∧
      t ∈ Set.Icc ((l + 1 : ℤ) / 4 : ℝ) ((l + 2 : ℤ) / 4 : ℝ) ∧
      green_grid_gap (1 / 4) ((k : ℝ) / 4) ((l : ℝ) / 4) ∧
      (l : ℝ) / 4 - (k : ℝ) / 4 ≤ t - s := by
  dsimp only
  obtain ⟨hs, ht⟩ := inward_gaps (by norm_num : (0 : ℝ) < 4) s t
  norm_num only [show (2 : ℝ) / 4 = 1 / 2 by norm_num] at hs ht
  -- Positivity of the integer difference gives one full quarter step.
  have hkl : (⌈4 * s⌉ + 1 : ℤ) < ⌊4 * t⌋ - 1 := by
    have hs' := Int.ceil_lt_add_one (4 * s)
    have ht' := Int.lt_floor_add_one (4 * t)
    have : (⌈4 * s⌉ : ℝ) + 1 < (⌊4 * t⌋ : ℝ) - 1 := by linarith only [hs', ht', hst]
    exact_mod_cast this
  have hdiff : (1 : ℝ) ≤ (↑(⌊4 * t⌋ - 1 : ℤ) - ↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ (⌊4 * t⌋ - 1) - (⌈4 * s⌉ + 1) by omega)
  refine ⟨⟨⌈4 * s⌉ + 1, rfl⟩, ⟨⌊4 * t⌋ - 1, rfl⟩, hs, ht, ?_, ?_,
    ⟨by norm_num, ?_⟩, ?_⟩
  · push_cast at hs ⊢
    constructor <;> linarith only [hs.1, hs.2]
  · push_cast at ht ⊢
    constructor <;> linarith only [ht.1, ht.2]
  · linarith only [hdiff]
  · linarith only [hs.1, ht.1]

/-- The printed unit spatial cells contain the upper-bound endpoints (`aux638`). -/
theorem green_upper_spatial_cells (n : ℕ+) (x y : ℝ) :
    (⌊x⌋ : ℝ) ∈ greenUpperSpaceMesh n ∧ (⌊y⌋ : ℝ) ∈ greenUpperSpaceMesh n ∧
      x ∈ Set.Icc (⌊x⌋ : ℝ) (⌊x⌋ + 1) ∧ y ∈ Set.Icc (⌊y⌋ : ℝ) (⌊y⌋ + 1) := by
  have hx := floor_cell (by norm_num : (0 : ℝ) < 1) x
  have hy := floor_cell (by norm_num : (0 : ℝ) < 1) y
  simp only [one_mul, div_one] at hx hy
  exact ⟨⟨⌊x⌋, div_one _⟩, ⟨⌊y⌋, div_one _⟩, hx, hy⟩

private theorem rounded_boxes {a R : ℝ} (ha : 1 ≤ a) {s t x : ℝ}
    (hs : s ∈ Set.Icc (-R) R) (ht : t ∈ Set.Icc (-R) R)
    (hx : x ∈ Set.Icc (-R) R) :
    (↑(⌈a * s⌉ + 1 : ℤ) / a : ℝ) ∈ Set.Icc (-(R + 2)) (R + 2) ∧
      (↑(⌊a * t⌋ - 1 : ℤ) / a : ℝ) ∈ Set.Icc (-(R + 2)) (R + 2) ∧
      (↑⌊a * x⌋ / a : ℝ) ∈ Set.Icc (-(R + 2)) (R + 2) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  obtain ⟨hs', ht'⟩ := inward_gaps ha0 s t
  have hx' := floor_cell ha0 x
  have hpos : 0 < 1 / a := by positivity
  have hsmall : 2 / a ≤ 2 := (div_le_iff₀ ha0).mpr (by linarith only [ha])
  have hsmall' : 1 / a ≤ 2 := (div_le_iff₀ ha0).mpr (by linarith only [ha])
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith only [hs.1, hs'.1, hpos]
  · linarith only [hs.2, hs'.2, hsmall]
  · linarith only [ht.1, ht'.2, hsmall]
  · linarith only [ht.2, ht'.1, hpos]
  · linarith only [hx.1, hx'.2, hsmall']
  · linarith only [hx.2, hx'.1]

/-- The original times belong to the short endpoint slabs in `aux569`. -/
theorem green_lower_time_cells (n : ℕ+) (s t : ℝ) :
    let s' := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let t' := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    s ∈ Set.Icc (s' - 2 / (n : ℝ) ^ 2) (s' - 1 / (n : ℝ) ^ 2) ∧
      t ∈ Set.Icc (t' + 1 / (n : ℝ) ^ 2) (t' + 2 / (n : ℝ) ^ 2) := by
  dsimp only
  obtain ⟨hs, ht⟩ := inward_gaps (by positivity : 0 < (n : ℝ) ^ 2) s t
  exact ⟨⟨by linarith only [hs.2], by linarith only [hs.1]⟩,
    ⟨by linarith only [ht.1], by linarith only [ht.2]⟩⟩

/-- Each rounded spatial endpoint gives an approved lower grid triple (`Z-cont2`, Step 1). -/
theorem green_lower_rounded_triple (C : ℝ) (n : ℕ+) (s t x : ℝ)
    (hs : s ∈ Set.Icc (-C * (n : ℝ)) (C * (n : ℝ)))
    (ht : t ∈ Set.Icc (-C * (n : ℝ)) (C * (n : ℝ)))
    (hx : x ∈ Set.Icc (-C * (n : ℝ)) (C * (n : ℝ)))
    (hst : 1 < t - s) (hn8 : (8 : ℝ) ≤ (n : ℝ) ^ 2) :
    ((↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2,
      (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2,
      (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ)) ∈
        greenGridTriples greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh C (1 / 2) n := by
  obtain ⟨hs', ht', _, _, hgap, _⟩ := green_lower_time_rounding n s t hst hn8
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hn2 : 1 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn]
  rw [neg_mul] at hs ht hx
  obtain ⟨hsbox, htbox, _⟩ := rounded_boxes hn2 hs ht hx
  obtain ⟨_, _, hxbox⟩ := rounded_boxes hn hs ht hx
  refine ⟨hs', ht', ⟨⌊(n : ℝ) * x⌋, rfl⟩, ?_, hgap⟩
  exact ⟨by change _ < _; linarith only [hgap.2], hsbox, htbox, hxbox, hgap.2⟩

/-- Each rounded spatial endpoint gives an approved upper grid triple (`Z-cont2`, Step 2). -/
theorem green_upper_rounded_triple (C : ℝ) (n : ℕ+) (s t x : ℝ)
    (hs : s ∈ Set.Icc (-C * (n : ℝ)) (C * (n : ℝ)))
    (ht : t ∈ Set.Icc (-C * (n : ℝ)) (C * (n : ℝ)))
    (hx : x ∈ Set.Icc (-C * (n : ℝ)) (C * (n : ℝ)))
    (hst : 1 < t - s) :
    ((↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4, (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4,
      (⌊x⌋ : ℝ)) ∈
        greenGridTriples greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C (1 / 4) n := by
  obtain ⟨hs', ht', _, _, _, _, hgap, _⟩ := green_upper_time_rounding n s t hst
  rw [neg_mul] at hs ht hx
  obtain ⟨hsbox, htbox, _⟩ := rounded_boxes (by norm_num : (1 : ℝ) ≤ 4) hs ht hx
  obtain ⟨_, _, hxbox⟩ := rounded_boxes (by norm_num : (1 : ℝ) ≤ 1) hs ht hx
  simp only [one_mul, div_one] at hxbox
  refine ⟨hs', ht', ⟨⌊x⌋, div_one _⟩, ?_, hgap⟩
  exact ⟨by change _ < _; linarith only [hgap.2], hsbox, htbox, hxbox, hgap.2⟩

end KPZErgodicity

end
