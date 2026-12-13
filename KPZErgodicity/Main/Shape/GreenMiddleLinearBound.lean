module

public import KPZErgodicity.Main.Shape.GreenUpperInterior

/-! Grid membership for the middle Green factors in `thm:Z-cont`. -/

@[expose] public section

namespace KPZErgodicity

open Set

/-- The fixed and free endpoints lie in the literal upper grid boxes when all
coordinates are bounded by the scale, using `greenSourceGridBox` and
`greenTerminalGridBox` (`thm:Z-cont`). -/
theorem green_middle_mem_grid
    (m : ℕ+) (a b x y : ℝ) (hab : a < b)
    (ha : a ∈ greenUpperTimeMesh m) (hb : b ∈ greenUpperTimeMesh m)
    (hgap : (1 / 4 : ℝ) ≤ b - a)
    (ha' : |a| ≤ (m : ℝ)) (hb' : |b| ≤ (m : ℝ))
    (hx : |x| ≤ (m : ℝ)) (hy : |y| ≤ (m : ℝ)) :
    (x ∈ greenUpperSpaceMesh m →
      (⟨(a, x, b, y), hab⟩ : ↥GreensCDRP.strictTimeOrderedQuadruples) ∈
        greenSourceGridBox greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh
          1 1 (1 / 4) m) ∧
    (y ∈ greenUpperSpaceMesh m →
      (⟨(a, x, b, y), hab⟩ : ↥GreensCDRP.strictTimeOrderedQuadruples) ∈
        greenTerminalGridBox greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh
          1 1 (1 / 4) m) := by
  -- The three fixed coordinates and the free coordinate satisfy their boxes.
  have hA := abs_le.mp ha'
  have hB := abs_le.mp hb'
  have hX := abs_le.mp hx
  have hY := abs_le.mp hy
  constructor
  · intro hmesh
    exact ⟨ha, hb, hmesh, ⟨hab, by simpa using hA, by simpa using hB,
      by simpa using hX, hgap⟩, ⟨by norm_num, hgap⟩, by simpa using hy⟩
  · intro hmesh
    exact ⟨ha, hb, hmesh, ⟨hab, by simpa using hA, by simpa using hB,
      by simpa using hY, hgap⟩, ⟨by norm_num, hgap⟩, by simpa using hx⟩


open MeasureTheory Filter
open scoped Topology ENNReal

/-- The two crossing inequalities and the literal grid errors control a middle
factor on a unit cell (`green_upper_crossing_cell_ae`, `green_lower_crossing_ae`). -/
theorem green_middle_cell_bound_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (hz : green_positive (Z ω)) (m : ℕ+)
      (_hs : greenSourceGridError ⟨Z ω, hz⟩ greenUpperTimeMesh greenUpperTimeMesh
        greenUpperSpaceMesh 1 1 (1 / 4) m ≤ ENNReal.ofReal 1)
      (_ht : greenTerminalGridError ⟨Z ω, hz⟩ greenUpperTimeMesh greenUpperTimeMesh
        greenUpperSpaceMesh 1 1 (1 / 4) m ≤ ENNReal.ofReal 1)
      (a b p q : ℝ) (hab : a < b)
      (_ha : a ∈ greenUpperTimeMesh m) (_hb : b ∈ greenUpperTimeMesh m)
      (_hgap : (1 / 4 : ℝ) ≤ b - a)
      (_ha' : |a| ≤ (m : ℝ)) (_hb' : |b| ≤ (m : ℝ))
      (_hp : |p| + 1 ≤ (m : ℝ)) (_hq : |q| + 1 ≤ (m : ℝ)),
      |greenGridLogError ⟨Z ω, hz⟩ ⟨(a, p, b, q), hab⟩| ≤ 3 * (m : ℝ) + 4 := by
  -- Both crossings and positivity hold simultaneously at every endpoint.
  filter_upwards [green_upper_crossing_cell_ae P W hW Z hZ,
    green_lower_crossing_ae P W hW Z hZ] with ω hu hl
  intro hz m hs ht a b p q hab ha hb hgap ha' hb' hp hq
  let i : ℝ := (⌊p⌋ : ℝ)
  let j : ℝ := (⌊q⌋ : ℝ)
  have hpc : p ∈ Icc i (i + 1) := ⟨Int.floor_le p, (Int.lt_floor_add_one p).le⟩
  have hqc : q ∈ Icc j (j + 1) := ⟨Int.floor_le q, (Int.lt_floor_add_one q).le⟩
  have hi : |i| ≤ (m : ℝ) := by
    apply abs_le.mpr
    have h := abs_le.mp (le_refl |p|)
    constructor <;> linarith only [h.1, h.2, hpc.1, hpc.2, hp]
  have hi1 : |i + 1| ≤ (m : ℝ) := by
    apply abs_le.mpr
    have h := abs_le.mp (le_refl |p|)
    constructor <;> linarith only [h.1, h.2, hpc.1, hpc.2, hp]
  have hj : |j| ≤ (m : ℝ) := by
    apply abs_le.mpr
    have h := abs_le.mp (le_refl |q|)
    constructor <;> linarith only [h.1, h.2, hqc.1, hqc.2, hq]
  have hp' : |p| ≤ (m : ℝ) := by linarith only [hp]
  have hq' : |q| ≤ (m : ℝ) := by linarith only [hq]
  have him : i ∈ greenUpperSpaceMesh m := ⟨⌊p⌋, by simp [i]⟩
  have hi1m : i + 1 ∈ greenUpperSpaceMesh m := ⟨⌊p⌋ + 1, by simp [i]⟩
  have hjm : j ∈ greenUpperSpaceMesh m := ⟨⌊q⌋, by simp [j]⟩
  let E := fun x y => greenGridLogError ⟨Z ω, hz⟩ ⟨(a, x, b, y), hab⟩
  -- The five slices and corners are members of the fixed-radius grid boxes.
  have hsource (x y : ℝ) (hx : |x| ≤ (m : ℝ)) (hy : |y| ≤ (m : ℝ))
      (hm : x ∈ greenUpperSpaceMesh m) : |E x y| ≤ (m : ℝ) := by
    have hmem := (green_middle_mem_grid m a b x y hab ha hb hgap ha' hb' hx hy).1 hm
    simpa only [E, one_mul] using
      green_source_grid_error_pointwise ⟨Z ω, hz⟩ _ _ _ _ _ _ m 1 (by norm_num) hs ⟨_, hmem⟩
  have hterminal (x y : ℝ) (hx : |x| ≤ (m : ℝ)) (hy : |y| ≤ (m : ℝ))
      (hm : y ∈ greenUpperSpaceMesh m) : |E x y| ≤ (m : ℝ) := by
    have hmem := (green_middle_mem_grid m a b x y hab ha hb hgap ha' hb' hx hy).2 hm
    simpa only [E, one_mul] using
      green_terminal_grid_error_pointwise ⟨Z ω, hz⟩ _ _ _ _ _ _ m 1 (by norm_num) ht ⟨_, hmem⟩
  have h₁ := abs_le.mp (hsource (i + 1) q hi1 hq' hi1m)
  have h₂ := abs_le.mp (hterminal p j hp' hj hjm)
  have h₃ := abs_le.mp (hsource (i + 1) j hi1 hj hi1m)
  have h₄ := abs_le.mp (hsource i q hi hq' him)
  have h₅ := abs_le.mp (hsource i j hi hj him)
  have hd : 0 < b - a := sub_pos.mpr hab
  have hrec : 1 / (b - a) ≤ 4 := by
    apply (div_le_iff₀ hd).2
    linarith only [hgap]
  -- Upper crossing gives the upper side, with its bounded corner correction.
  have hupper := hu a b hab i j p q (-1 / 24) hpc hqc
  have hupper' : E p q ≤ E (i + 1) q + E p j - E (i + 1) j + 1 / (b - a) := by
    simpa only [E, ← green_upper_interior_error_eq] using hupper
  -- Lower crossing at the left corners gives the opposite side after logs.
  have hpos (x y : ℝ) : 0 < GreensCDRP.greenFunction (Z ω) 1 a x b y hab :=
    mul_pos (GreensCDRP.HeatKernel.heat_pos hd _) (hz ⟨(a, x, b, y), hab.le⟩)
  have hcross := hl.2 a b hab i j p q hpc.1 hqc.1
  have hlog := Real.log_le_log (div_pos (mul_pos (hpos i q) (hpos p j)) (hpos i j)) hcross
  rw [Real.log_div (mul_pos (hpos i q) (hpos p j)).ne' (hpos i j).ne',
    Real.log_mul (hpos i q).ne' (hpos p j).ne'] at hlog
  have hprod1 : (q - j) * (p - i) ≤ 1 := by
    have h := mul_le_mul (show q - j ≤ 1 by linarith only [hqc.2])
      (show p - i ≤ 1 by linarith only [hpc.2]) (sub_nonneg.mpr hpc.1) (by norm_num)
    linarith only [h]
  have hquad : ((q - i) ^ 2 + (j - p) ^ 2 - (j - i) ^ 2 - (q - p) ^ 2) /
      (2 * (b - a)) ≤ 1 / (b - a) := by
    rw [show (q - i) ^ 2 + (j - p) ^ 2 - (j - i) ^ 2 - (q - p) ^ 2 =
      2 * ((q - j) * (p - i)) by ring]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (b - a))).2
    field_simp
    linarith only [hprod1]
  have hlower : E i q + E p j - E i j - 1 / (b - a) ≤ E p q := by
    dsimp only [E, greenGridLogError]
    rw [sub_div, sub_div, add_div] at hquad
    linarith only [hlog, hquad]
  apply abs_le.mpr
  constructor <;> linarith only [hupper', hlower, h₁.1, h₁.2, h₂.1, h₂.2,
    h₃.1, h₃.2, h₄.1, h₄.2, h₅.1, h₅.2, hrec]


/-- Eventual literal source and terminal grid estimates yield a shared linear
bound for all actual quarter-mesh middle factors (`green_middle_cell_bound_ae`,
`thm:Z-cont`). -/
theorem green_middle_linear_bound_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ hz : green_positive (Z ω),
      (∀ᶠ m : ℕ+ in atTop, greenSourceGridError ⟨Z ω, hz⟩
        greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh 1 1 (1 / 4) m ≤
          ENNReal.ofReal 1) →
      (∀ᶠ m : ℕ+ in atTop, greenTerminalGridError ⟨Z ω, hz⟩
        greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh 1 1 (1 / 4) m ≤
          ENNReal.ofReal 1) →
      ∀ D : ℝ, 0 ≤ D → ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ+) (a b p q : ℝ)
        (hab : a < b), a ∈ greenUpperTimeMesh n → b ∈ greenUpperTimeMesh n →
        (1 / 4 : ℝ) ≤ b - a → |a| ≤ D * (n : ℝ) → |b| ≤ D * (n : ℝ) →
        |Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) +
          (b - a) / 24 + (q - p) ^ 2 / (2 * (b - a))| ≤
          K * ((n : ℝ) + |p| + |q| + 1) := by
  filter_upwards [green_middle_cell_bound_ae P W hW Z hZ] with ω hcell
  intro hz hs ht D hD
  -- A common cutoff works for both literal normalized errors.
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.and ht)
  refine ⟨3 * (N : ℝ) + 6 * D + 20, by positivity, ?_⟩
  intro n a b p q hab ha hb hgap ha' hb'
  let R : ℝ := |a| + |b| + |p| + |q| + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let m : ℕ+ := ⟨(N : ℕ) + ⌈R⌉₊ + 1, by omega⟩
  have hmN : N ≤ m := by
    change (N : ℕ) ≤ (N : ℕ) + ⌈R⌉₊ + 1
    omega
  have hm : (m : ℝ) = (N : ℝ) + (⌈R⌉₊ : ℝ) + 1 := by
    dsimp [m]
    push_cast
    rfl
  have hceil : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  have hceil' : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one hR
  have hmR : R + 1 ≤ (m : ℝ) := by
    have hNp : (0 : ℝ) ≤ N := by positivity
    linarith only [hm, hceil, hNp]
  have hmup : (m : ℝ) ≤ (N : ℝ) + R + 2 := by linarith only [hm, hceil']
  have hmA : |a| ≤ (m : ℝ) := by dsimp [R] at hmR; have := abs_nonneg b; have := abs_nonneg p; have := abs_nonneg q; linarith
  have hmB : |b| ≤ (m : ℝ) := by dsimp [R] at hmR; have := abs_nonneg a; have := abs_nonneg p; have := abs_nonneg q; linarith
  have hmP : |p| + 1 ≤ (m : ℝ) := by dsimp [R] at hmR; have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg q; linarith
  have hmQ : |q| + 1 ≤ (m : ℝ) := by dsimp [R] at hmR; have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg p; linarith
  have ham : a ∈ greenUpperTimeMesh m := ha
  have hbm : b ∈ greenUpperTimeMesh m := hb
  have hbnd := hcell hz m (hN m hmN).1 (hN m hmN).2 a b p q hab ham hbm hgap hmA hmB hmP hmQ
  change |Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) +
    (b - a) / 24 + (q - p) ^ 2 / (2 * (b - a))| ≤ 3 * (m : ℝ) + 4 at hbnd
  -- The ceiling grows at most linearly in the original box and endpoint sizes.
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  have hp0 := abs_nonneg p
  have hq0 := abs_nonneg q
  have hN0 : (0 : ℝ) ≤ N := by positivity
  dsimp [R] at hmup
  nlinarith [mul_nonneg hN0 (by linarith : 0 ≤ (n : ℝ) + |p| + |q|),
    mul_nonneg hD (by linarith : 0 ≤ (n : ℝ) + |p| + |q| + 1)]

end KPZErgodicity

end
