module

public import KPZErgodicity.Main.Shape.GreenShapeMesh
public import KPZErgodicity.Main.Shape.CghGridGuards
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenSourceGridBox
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenTerminalGridBox
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

/-! Double-discrete corner control at the unknown Green mean rate.
The accepted point tail and mesh counts are combined as prescribed by
`runs/KM-PROVE-GREEN-NEXT/carrier.md`; no manuscript comparison is claimed. -/

namespace KPZErgodicity

open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- The two-endpoint corner carrier from `runs/KM-PROVE-GREEN-NEXT/carrier.md`,
using exactly two copies of the accepted `greenGridTriples` carrier. -/
def greenGridCorners (S T V : ℕ+ → Set ℝ) (C δ : ℝ) (n : ℕ+) :
    Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.2.1, p.2.1) ∈ greenGridTriples S T V C δ n ∧
    (p.1, p.2.2.1, p.2.2.2) ∈ greenGridTriples S T V C δ n}

private theorem corner_count_le (S T V : ℕ+ → Set ℝ) (C δ : ℝ) (n : ℕ+) :
    (greenGridCorners S T V C δ n).encard ≤ (greenGridCount S T V C δ n) ^ 2 := by
  -- The carrier injects into the Cartesian square of the accepted triple carrier.
  let f : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
    fun p => ((p.1, p.2.2.1, p.2.1), (p.1, p.2.2.1, p.2.2.2))
  have hf : Function.Injective f := by
    rintro ⟨s, x, t, y⟩ ⟨s', x', t', y'⟩ h
    have hs := congrArg (fun q => q.1.1) h
    have hx := congrArg (fun q => q.1.2.2) h
    have ht := congrArg (fun q => q.1.2.1) h
    have hy := congrArg (fun q => q.2.2.2) h
    exact Prod.ext hs (Prod.ext hx (Prod.ext ht hy))
  have hmap : Set.MapsTo f (greenGridCorners S T V C δ n)
      (greenGridTriples S T V C δ n ×ˢ greenGridTriples S T V C δ n) :=
    fun _ hp => hp
  simpa only [Set.encard_prod, pow_two, greenGridCount] using
    Set.encard_le_encard_of_injOn hmap hf.injOn

/-- The corner injection and `green_lower_mesh_count` give an order-sixteen
bound, as required by `runs/KM-PROVE-GREEN-NEXT/carrier.md`. -/
theorem green_lower_corner_count (C δ : ℝ) (n : ℕ+) :
    (greenGridCorners greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh C δ n).encard ≤
      (((2 * (⌈|C|⌉₊ + 3) + 1) ^ 3) ^ 2 * (n : ℕ) ^ 16 : ℕ) := by
  have h := (corner_count_le greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh C δ n).trans
    (pow_le_pow_left' (green_lower_mesh_count C δ n) 2)
  convert h using 1
  push_cast
  ring

/-- The corner injection and `green_upper_mesh_count` give an order-six bound,
as required by `runs/KM-PROVE-GREEN-NEXT/carrier.md`. -/
theorem green_upper_corner_count (C δ : ℝ) (n : ℕ+) :
    (greenGridCorners greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C δ n).encard ≤
      (((8 * (⌈|C|⌉₊ + 3) + 1) ^ 2 * (2 * (⌈|C|⌉₊ + 3) + 1)) ^ 2 *
        (n : ℕ) ^ 6 : ℕ) := by
  have h := (corner_count_le greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C δ n).trans
    (pow_le_pow_left' (green_upper_mesh_count C δ n) 2)
  convert h using 1
  push_cast
  ring

private theorem corners_mono {S T V : ℕ+ → Set ℝ} {C D δ γ : ℝ}
    (hCD : C ≤ D) (hγ : 0 < γ) (hγδ : γ ≤ δ) (n : ℕ+) :
    greenGridCorners S T V C δ n ⊆ greenGridCorners S T V D γ n := by
  have hR : greenRoundedRadius C n ≤ greenRoundedRadius D n := by
    change C * (n : ℝ) + 2 ≤ D * (n : ℝ) + 2
    exact add_le_add (mul_le_mul_of_nonneg_right hCD
      (show 0 ≤ (n : ℝ) by exact_mod_cast Nat.zero_le (n : ℕ))) le_rfl
  have htr : greenGridTriples S T V C δ n ⊆ greenGridTriples S T V D γ n := by
    intro p hp
    obtain ⟨hs, ht, hx, ⟨hst, hsbox, htbox, hxbox, hgap⟩, _⟩ := hp
    refine ⟨hs, ht, hx, ⟨hst, ?_, ?_, ?_, hγδ.trans hgap⟩, hγ, hγδ.trans hgap⟩
    · exact ⟨(neg_le_neg hR).trans hsbox.1, hsbox.2.trans hR⟩
    · exact ⟨(neg_le_neg hR).trans htbox.1, htbox.2.trans hR⟩
    · exact ⟨(neg_le_neg hR).trans hxbox.1, hxbox.2.trans hR⟩
  exact fun _ hp => ⟨htr hp.1, htr hp.2⟩

private theorem corner_duration {S T V : ℕ+ → Set ℝ} {C δ : ℝ} {n : ℕ+}
    {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ greenGridCorners S T V C δ n) :
    p.1 < p.2.2.1 ∧ δ ≤ p.2.2.1 - p.1 ∧
      p.2.2.1 - p.1 ≤ 2 * (C + 2) * (n : ℝ) := by
  obtain ⟨_, _, _, ⟨hst, hs, ht, _, hgap⟩, _⟩ := hp.1
  refine ⟨hst, hgap, ?_⟩
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  dsimp only [greenRoundedRadius] at hs ht
  linarith only [hs.1, ht.2, hn]

/-- The integer free endpoints in the symmetric linear box used by `gridAnchors`. -/
def anchorIntegers (R : ℕ) (n : ℕ+) : Finset ℤ :=
  Finset.Icc (-((R * (n : ℕ) : ℕ) : ℤ)) ((R * (n : ℕ) : ℕ) : ℤ)

/-- Floor anchors for either orientation of the grid boxes in `lm:Z-grid`. -/
def gridAnchors (source : Bool) (S T V : ℕ+ → Set ℝ)
    (C δ : ℝ) (R : ℕ) (n : ℕ+) : Set (ℝ × ℝ × ℝ × ℝ) :=
  (fun q : (ℝ × ℝ × ℝ) × ℤ =>
    if source then (q.1.1, q.1.2.2, q.1.2.1, (q.2 : ℝ))
    else (q.1.1, (q.2 : ℝ), q.1.2.1, q.1.2.2)) ''
    (greenGridTriples S T V C δ n ×ˢ (↑(anchorIntegers R n) : Set ℤ))

private theorem anchor_integers_count (R : ℕ) (n : ℕ+) :
    (anchorIntegers R n).card ≤ (2 * R + 1) * (n : ℕ) := by
  -- The interval has exactly twice its radius plus one integer.
  have hn : 1 ≤ (n : ℕ) := n.pos
  simp only [anchorIntegers, Int.card_Icc]
  have h : (((R * (n : ℕ) : ℕ) : ℤ) + 1 - -((R * (n : ℕ) : ℕ) : ℤ)) =
      ((2 * R * (n : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]
  nlinarith only [hn]

/-- `greenGridCount` bounds the number of floor anchors in either orientation. -/
theorem grid_anchors_count (source : Bool) (S T V : ℕ+ → Set ℝ)
    (C δ : ℝ) (R K d : ℕ)
    (hcount : ∀ n : ℕ+, greenGridCount S T V C δ n ≤ (K * (n : ℕ) ^ d : ℕ))
    (n : ℕ+) :
    (gridAnchors source S T V C δ R n).encard ≤
      (K * (2 * R + 1) * (n : ℕ) ^ (d + 1) : ℕ) := by
  -- Encode each anchor by its triple and its integer free endpoint.
  let f : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × ℤ := fun p =>
    if source then ((p.1, p.2.2.1, p.2.1), ⌊p.2.2.2⌋)
    else ((p.1, p.2.2.1, p.2.2.2), ⌊p.2.1⌋)
  have hf : Set.InjOn f (gridAnchors source S T V C δ R n) := by
    intro p hp q hq heq
    obtain ⟨⟨⟨s, t, v⟩, z⟩, _, rfl⟩ := hp
    obtain ⟨⟨⟨s', t', v'⟩, z'⟩, _, rfl⟩ := hq
    cases source <;> simp only [Bool.false_eq_true, ↓reduceIte, f,
      Int.floor_intCast] at heq ⊢ <;> cases heq <;> rfl
  have hmap : Set.MapsTo f (gridAnchors source S T V C δ R n)
      (greenGridTriples S T V C δ n ×ˢ (↑(anchorIntegers R n) : Set ℤ)) := by
    intro p hp
    obtain ⟨⟨⟨s, t, v⟩, z⟩, hmem, rfl⟩ := hp
    cases source <;> simpa only [Bool.false_eq_true, ↓reduceIte, f, Int.floor_intCast] using hmem
  calc
    _ ≤ (greenGridTriples S T V C δ n ×ˢ
        (↑(anchorIntegers R n) : Set ℤ)).encard := Set.encard_le_encard_of_injOn hmap hf

    _ = greenGridCount S T V C δ n * (anchorIntegers R n).card := by
      rw [Set.encard_prod, Set.encard_coe_eq_coe_finsetCard, greenGridCount]
    _ ≤ (K * (n : ℕ) ^ d : ℕ∞) * (((2 * R + 1) * (n : ℕ) : ℕ) : ℕ∞) :=
      mul_le_mul' (hcount n) (by exact_mod_cast anchor_integers_count R n)
    _ = (K * (2 * R + 1) * (n : ℕ) ^ (d + 1) : ℕ) := by
      push_cast
      rw [pow_succ]
      ring

/-- Floor anchors retain the duration bounds of `greenGridTriples`. -/
theorem grid_anchors_duration (source : Bool) (S T V : ℕ+ → Set ℝ)
    (C δ : ℝ) (R : ℕ) (n : ℕ+) {p : ℝ × ℝ × ℝ × ℝ}
    (hp : p ∈ gridAnchors source S T V C δ R n) :
    p.1 < p.2.2.1 ∧ δ ≤ p.2.2.1 - p.1 ∧
      p.2.2.1 - p.1 ≤ 2 * (C + 2) * (n : ℝ) := by
  -- Both orientations retain the time coordinates of the accepted triple.
  obtain ⟨⟨⟨s, t, v⟩, z⟩, ⟨ht, _⟩, rfl⟩ := hp
  obtain ⟨_, _, _, ⟨hst, hs, ht, _, hgap⟩, _⟩ := ht
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  dsimp only [greenRoundedRadius] at hs ht
  cases source <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨hst, hgap, by linarith only [hs.1, ht.2, hn]⟩

private theorem floor_mem_anchorIntegers {M x : ℝ} {R : ℕ} {n : ℕ+}
    (hR : M + 1 ≤ R) (hx : |x| ≤ M * (n : ℝ)) :
    ⌊x⌋ ∈ anchorIntegers R n := by
  -- One extra unit absorbs the downward rounding at the lower endpoint.
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  have hm := (abs_le.mp hx)
  have hmul := mul_le_mul_of_nonneg_right hR (show 0 ≤ (n : ℝ) by positivity)
  simp only [anchorIntegers, Finset.mem_Icc]
  constructor
  · apply Int.le_floor.mpr
    push_cast
    nlinarith only [hm.1, hmul, hn]
  · apply Int.floor_le_iff.mpr
    push_cast
    nlinarith only [hm.2, hmul, hn]

private theorem padded_triple {S T V : ℕ+ → Set ℝ} {C δ : ℝ} {n : ℕ+}
    {q : ℝ × ℝ × ℝ} (hs : q.1 ∈ S n) (ht : q.2.1 ∈ T n)
    (hv : q.2.2 ∈ V n)
    (hbox : q ∈ GreensCDRP.timeSpaceTripleGapBox (C * (n : ℝ)) (C * (n : ℝ)) δ)
    (hgap : green_grid_gap δ q.1 q.2.1) : q ∈ greenGridTriples S T V C δ n := by
  -- The approved triple carrier has two units of padding on each coordinate.
  obtain ⟨hst, hsbox, htbox, hvbox, hd⟩ := hbox
  rcases hsbox with ⟨hslo, hshi⟩
  rcases htbox with ⟨htlo, hthi⟩
  rcases hvbox with ⟨hvlo, hvhi⟩
  refine ⟨hs, ht, hv, ⟨hst, ?_, ?_, ?_, hd⟩, hgap⟩ <;>
    dsimp only [greenRoundedRadius, Set.mem_Icc] at * <;> constructor <;> linarith

/-- The floor of a free terminal endpoint in `greenSourceGridBox` is an anchor. -/
theorem source_floor_anchor {S T V : ℕ+ → Set ℝ} {C M δ : ℝ} {R : ℕ}
    {n : ℕ+} (hR : M + 1 ≤ R) {p : GreensCDRP.strictTimeOrderedQuadruples}
    (hp : p ∈ greenSourceGridBox S T V C M δ n) :
    (p.1.1, p.1.2.1, p.1.2.2.1, ((⌊p.1.2.2.2⌋ : ℤ) : ℝ)) ∈
      gridAnchors true S T V C δ R n := by
  -- Retain the source triple and round only the free terminal endpoint.
  obtain ⟨hs, ht, hv, hbox, hgap, hfree⟩ := hp
  exact ⟨((p.1.1, p.1.2.2.1, p.1.2.1), ⌊p.1.2.2.2⌋),
    ⟨padded_triple hs ht hv hbox hgap, floor_mem_anchorIntegers hR hfree⟩, rfl⟩

/-- The floor of a free source endpoint in `greenTerminalGridBox` is an anchor. -/
theorem terminal_floor_anchor {S T V : ℕ+ → Set ℝ} {C M δ : ℝ} {R : ℕ}
    {n : ℕ+} (hR : M + 1 ≤ R) {p : GreensCDRP.strictTimeOrderedQuadruples}
    (hp : p ∈ greenTerminalGridBox S T V C M δ n) :
    (p.1.1, ((⌊p.1.2.1⌋ : ℤ) : ℝ), p.1.2.2.1, p.1.2.2.2) ∈
      gridAnchors false S T V C δ R n := by
  -- Retain the terminal triple and round only the free source endpoint.
  obtain ⟨hs, ht, hv, hbox, hgap, hfree⟩ := hp
  exact ⟨((p.1.1, p.1.2.2.1, p.1.2.2.2), ⌊p.1.2.1⌋),
    ⟨padded_triple hs ht hv hbox hgap, floor_mem_anchorIntegers hR hfree⟩, rfl⟩

private theorem finite_grid_eventually
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω) (A : ℕ+ → Set (ℝ × ℝ × ℝ × ℝ))
    (a₀ C δ ε : ℝ) (K d : ℕ)
    (hduration : ∀ (n : ℕ+) {p}, p ∈ A n →
      p.1 < p.2.2.1 ∧ δ ≤ p.2.2.1 - p.1 ∧
        p.2.2.1 - p.1 ≤ 2 * (C + 2) * (n : ℝ))
    (hcount : ∀ n : ℕ+, (A n).encard ≤
      (K * (n : ℕ) ^ d : ℕ))
    (b : ℝ) (hb : 0 < b) (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (htail : ∀ n : ℕ, n₀ ≤ n → ∀ p : GreensCDRP.strictTimeOrderedQuadruples,
      δ ≤ p.1.2.2.1 - p.1.1 → p.1.2.2.1 - p.1.1 ≤ 2 * (C + 2) * (n : ℝ) →
      P {ω | 0 < GreensCDRP.normalizedGreen (Z ω) 1
          p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le ∧
        ε * (n : ℝ) < |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
          p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) +
          Real.log (GreensCDRP.heat (p.1.2.2.1 - p.1.1) 0) -
          a₀ * (p.1.2.2.1 - p.1.1)|} ≤
        ENNReal.ofReal (2 * Real.exp (-b * (n : ℝ)))) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      ∀ p ∈ A n, ∃ hst : p.1 < p.2.2.1,
        0 < GreensCDRP.normalizedGreen (Z ω) 1 p.1 p.2.1 p.2.2.1 p.2.2.2 hst.le →
        |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
          p.1 p.2.1 p.2.2.1 p.2.2.2 hst.le) +
          Real.log (GreensCDRP.heat (p.2.2.1 - p.1) 0) - a₀ * (p.2.2.1 - p.1)| ≤
          ε * (n : ℝ) := by
  classical
  let scale (k : ℕ) : ℕ+ := ⟨k + n₀, by omega⟩
  let E (n : ℕ+) (p : A n) : Set Ω :=
    {ω | 0 < GreensCDRP.normalizedGreen (Z ω) 1
        p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 (hduration _ p.2).1.le ∧
      ε * (n : ℝ) < |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
        p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 (hduration _ p.2).1.le) +
        Real.log (GreensCDRP.heat (p.1.2.2.1 - p.1.1) 0) -
        a₀ * (p.1.2.2.1 - p.1.1)|}
  let B (k : ℕ) : Set Ω := ⋃ p : A (scale k), E (scale k) p
  have hbound (k : ℕ) : P (B k) ≤ ENNReal.ofReal
      ((K : ℝ) * (k + n₀ : ℝ) ^ d * (2 * Real.exp (-b * (k + n₀)))) := by
    let n := scale k
    let := (Set.finite_of_encard_le_coe (hcount n)).fintype
    have hcard : Fintype.card (A n) ≤ K * (n : ℕ) ^ d := by
      exact_mod_cast (Set.coe_fintypeCard _).trans_le (hcount n)
    have hE (p : A n) :
        P (E n p) ≤ ENNReal.ofReal (2 * Real.exp (-b * (n : ℝ))) :=
      htail n (by change n₀ ≤ k + n₀; omega)
        ⟨p.1, (hduration _ p.2).1⟩ (hduration _ p.2).2.1 (hduration _ p.2).2.2
    -- Finite union bound; the probabilities are outer measures, so no measurability is needed.
    calc
      P (B k) ≤ ∑ p : A n, P (E n p) :=
        measure_iUnion_fintype_le P _
      _ ≤ ∑ _p : A n,
          ENNReal.ofReal (2 * Real.exp (-b * (n : ℝ))) := Finset.sum_le_sum fun p _ => hE p
      _ ≤ (K * (n : ℕ) ^ d : ℕ) * ENNReal.ofReal (2 * Real.exp (-b * (n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast hcard) _
      _ = ENNReal.ofReal
          ((K : ℝ) * (k + n₀ : ℝ) ^ d * (2 * Real.exp (-b * (k + n₀)))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [n, scale, PNat.mk_coe, Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
  -- Polynomial times exponential is summable, including the shifted initial scale.
  have hs : Summable (fun k : ℕ => (K : ℝ) * (k + n₀ : ℝ) ^ d *
      (2 * Real.exp (-b * (k + n₀)))) := by
    have h := ((summable_nat_add_iff n₀).2
      (Real.summable_pow_mul_exp_neg_nat_mul d hb)).mul_left ((K : ℝ) * 2)
    convert h using 1
    ext k
    push_cast
    ring
  have hsum : (∑' k, P (B k)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_lt_top.ne (ENNReal.tsum_le_tsum hbound)
  -- Outer-measure Borel--Cantelli excludes every bad point eventually.
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine ⟨N + n₀, fun n hn p hp => ⟨(hduration _ hp).1, fun hpos => ?_⟩⟩
  have hkn : N ≤ (n : ℕ) - n₀ := by omega
  have heq : scale ((n : ℕ) - n₀) = n := by
    apply Subtype.ext
    change (n : ℕ) - n₀ + n₀ = (n : ℕ)
    omega
  have hnot := hN ((n : ℕ) - n₀) hkn
  change ω ∉ ⋃ p : A (scale ((n : ℕ) - n₀)),
    E (scale ((n : ℕ) - n₀)) p at hnot
  rw [heq] at hnot
  apply le_of_not_gt
  intro hdev
  exact hnot (Set.mem_iUnion.2 ⟨⟨p, hp⟩, hpos, hdev⟩)

/-- `green_unknown_centered_point_tail`, `green_lower_mesh_count`, and
`green_upper_mesh_count` imply simultaneous corner control on both exact
meshes, by the injection, union bound, Borel--Cantelli, and countable
cofinalization prescribed in `runs/KM-PROVE-GREEN-NEXT/carrier.md`.
The same literal mean, supremum, and positive-duration limit witnesses are
chosen before all parameters. The union retains both triple guards at both
endpoints; the strict order is supplied with each estimate. -/
theorem green_unknown_centered_corner_control
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ m : Set.Ioi (0 : ℝ) → ℝ,
      (∀ d, GreensCDRP.normalized_green_mean_value P Z d (m d)) ∧
      ∃ a₀ : ℝ,
        IsLUB (Set.range (fun d : Set.Ioi (0 : ℝ) => m d / d.1)) a₀ ∧
        Tendsto (fun d : Set.Ioi (0 : ℝ) => m d / d.1)
          (Filter.comap Subtype.val atTop) (𝓝 a₀) ∧
        ∀ᵐ ω ∂P, green_positive (Z ω) ∧
          ∀ C δ ε : ℝ, 0 < C → 0 < δ → 0 < ε →
            ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
              ∀ p ∈ greenGridCorners greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh C δ n ∪
                greenGridCorners greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C δ n,
                ∃ hst : p.1 < p.2.2.1,
                  0 < GreensCDRP.normalizedGreen (Z ω) 1 p.1 p.2.1 p.2.2.1 p.2.2.2 hst.le ∧
                  |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
                    p.1 p.2.1 p.2.2.1 p.2.2.2 hst.le) +
                    Real.log (GreensCDRP.heat (p.2.2.1 - p.1) 0) - a₀ * (p.2.2.1 - p.1)| ≤
                    ε * (n : ℝ) := by
  obtain ⟨m, hm, a₀, hlub, hlim, hpoint⟩ := green_unknown_centered_point_tail P W hW Z hZ
  refine ⟨m, hm, a₀, hlub, hlim, ?_⟩
  have hfixed (C δ ε : ℝ) (hC : 0 < C) (hδ : 0 < δ) (hε : 0 < ε) :
      ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
        ∀ p ∈ greenGridCorners greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh C δ n ∪
          greenGridCorners greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C δ n,
          ∃ hst : p.1 < p.2.2.1,
            0 < GreensCDRP.normalizedGreen (Z ω) 1 p.1 p.2.1 p.2.2.1 p.2.2.2 hst.le →
            |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
              p.1 p.2.1 p.2.2.1 p.2.2.2 hst.le) +
              Real.log (GreensCDRP.heat (p.2.2.1 - p.1) 0) - a₀ * (p.2.2.1 - p.1)| ≤
              ε * (n : ℝ) := by
    -- The uniform point tail uses C+2, absorbing the padding for every positive scale.
    obtain ⟨b, hb, n₀, hn₀, htail⟩ := hpoint ε (C + 2) δ hε (by linarith) hδ
    have hL := finite_grid_eventually P Z (greenGridCorners greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh C δ)
      a₀ C δ ε _ 16 (fun _ _ hp => corner_duration hp) (green_lower_corner_count C δ) b hb n₀ hn₀ htail
    have hU := finite_grid_eventually P Z (greenGridCorners greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C δ)
      a₀ C δ ε _ 6 (fun _ _ hp => corner_duration hp) (green_upper_corner_count C δ) b hb n₀ hn₀ htail
    filter_upwards [hL, hU] with ω hωL hωU
    obtain ⟨NL, hNL⟩ := hωL
    obtain ⟨NU, hNU⟩ := hωU
    refine ⟨max NL NU, fun n hn p hp => ?_⟩
    rcases hp with hp | hp
    · exact hNL n ((le_max_left _ _).trans hn) p hp
    · exact hNU n ((le_max_right _ _).trans hn) p hp
  -- Only integer radii and reciprocal positive thresholds enter this intersection.
  have hall := ae_all_iff.2 fun R : ℕ => ae_all_iff.2 fun j : ℕ =>
    ae_all_iff.2 fun k : ℕ => hfixed (R + 1) (1 / (j + 1)) (1 / (k + 1))
      (by positivity) (by positivity) (by positivity)
  filter_upwards [hall, cgh_green_positive_ae P W hW Z hZ] with ω hω hpos
  refine ⟨hpos, fun C δ ε _hC hδ hε => ?_⟩
  obtain ⟨R, hR⟩ := exists_nat_gt C
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hω R j k
  refine ⟨N, fun n hn p hp => ?_⟩
  have hCR : C ≤ (R : ℝ) + 1 := by linarith only [hR]
  have hp' : p ∈
      greenGridCorners greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh
        (R + 1) (1 / (j + 1)) n ∪
      greenGridCorners greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh
        (R + 1) (1 / (j + 1)) n := by
    rcases hp with hp | hp
    · exact Or.inl (corners_mono hCR (by positivity) hj.le n hp)
    · exact Or.inr (corners_mono hCR (by positivity) hj.le n hp)
  obtain ⟨hst, hgood⟩ := hN n hn p hp'
  have hpval : 0 < GreensCDRP.normalizedGreen (Z ω) 1 p.1 p.2.1 p.2.2.1 p.2.2.2 hst.le :=
    hpos ⟨p, hst.le⟩
  refine ⟨hst, hpval, (hgood hpval).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hk.le (by exact_mod_cast Nat.zero_le (n : ℕ))

/-- The point-tail estimate `green_unknown_centered_point_tail` gives simultaneous
control at the floor anchors of both literal grid boxes (`lm:Z-grid`, discrete
step). The mean and its positive-duration asymptotic rate remain literal. -/
theorem green_unknown_centered_grid_anchor_control
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (S T V : ℕ+ → Set ℝ) (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (hcount : green_grid_polynomial_count S T V C δ) :
    ∃ m : Set.Ioi (0 : ℝ) → ℝ,
      (∀ d, GreensCDRP.normalized_green_mean_value P Z d (m d)) ∧
      ∃ a₀ : ℝ,
        IsLUB (Set.range (fun d : Set.Ioi (0 : ℝ) => m d / d.1)) a₀ ∧
        Tendsto (fun d : Set.Ioi (0 : ℝ) => m d / d.1)
          (Filter.comap Subtype.val atTop) (𝓝 a₀) ∧
        ∀ᵐ ω ∂P, green_positive (Z ω) ∧
          ∀ M ε : ℝ, 0 < M → 0 < ε →
            ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
              (∀ p ∈ greenSourceGridBox S T V C M δ n,
                |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
                  p.1.1 p.1.2.1 p.1.2.2.1 ((⌊p.1.2.2.2⌋ : ℤ) : ℝ) p.2.le) +
                  Real.log (GreensCDRP.heat (p.1.2.2.1 - p.1.1) 0) -
                  a₀ * (p.1.2.2.1 - p.1.1)| ≤ ε * (n : ℝ)) ∧
              (∀ p ∈ greenTerminalGridBox S T V C M δ n,
                |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
                  p.1.1 ((⌊p.1.2.1⌋ : ℤ) : ℝ) p.1.2.2.1 p.1.2.2.2 p.2.le) +
                  Real.log (GreensCDRP.heat (p.1.2.2.1 - p.1.1) 0) -
                  a₀ * (p.1.2.2.1 - p.1.1)| ≤ ε * (n : ℝ)) := by
  obtain ⟨m, hm, a₀, hlub, hlim, hpoint⟩ := green_unknown_centered_point_tail P W hW Z hZ
  obtain ⟨K, d, _, hcount⟩ := hcount
  refine ⟨m, hm, a₀, hlub, hlim, ?_⟩
  have hfixed (R k : ℕ) (source : Bool) :
      ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
        ∀ p ∈ gridAnchors source S T V C δ R n, ∃ hst : p.1 < p.2.2.1,
          0 < GreensCDRP.normalizedGreen (Z ω) 1 p.1 p.2.1 p.2.2.1 p.2.2.2 hst.le →
          |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1 p.2.1 p.2.2.1 p.2.2.2 hst.le) +
            Real.log (GreensCDRP.heat (p.2.2.1 - p.1) 0) - a₀ * (p.2.2.1 - p.1)| ≤
            (1 / (k + 1 : ℝ)) * (n : ℝ) := by
    -- Apply the same finite-union calculation to either orientation.
    obtain ⟨b, hb, n₀, hn₀, htail⟩ :=
      hpoint (1 / (k + 1)) (C + 2) δ (by positivity) (by linarith) hδ
    exact finite_grid_eventually P Z (gridAnchors source S T V C δ R)
      a₀ C δ (1 / (k + 1)) (K * (2 * R + 1)) (d + 1)
      (fun n _ hp => grid_anchors_duration source S T V C δ R n hp)
      (grid_anchors_count source S T V C δ R K d hcount) b hb n₀ hn₀ htail
  -- Intersect the countable integer radii and reciprocal error thresholds.
  have hall := ae_all_iff.2 fun R : ℕ => ae_all_iff.2 fun k : ℕ =>
    ae_all_iff.2 fun source : Bool => hfixed R k source
  filter_upwards [hall, cgh_green_positive_ae P W hW Z hZ] with ω hω hpos
  refine ⟨hpos, fun M ε _hM hε => ?_⟩
  obtain ⟨R, hR⟩ := exists_nat_gt (M + 1)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨Ns, hs⟩ := hω R k true
  obtain ⟨Nt, ht⟩ := hω R k false
  refine ⟨max Ns Nt, fun n hn => ⟨?_, ?_⟩⟩
  · intro p hp
    have ha := source_floor_anchor hR.le hp
    obtain ⟨hst, hgood⟩ := hs n ((le_max_left _ _).trans hn) _ ha
    have hpval := hpos ⟨(p.1.1, p.1.2.1, p.1.2.2.1, ((⌊p.1.2.2.2⌋ : ℤ) : ℝ)), hst.le⟩
    exact (hgood hpval).trans (mul_le_mul_of_nonneg_right hk.le (by positivity))
  · intro p hp
    have ha := terminal_floor_anchor hR.le hp
    obtain ⟨hst, hgood⟩ := ht n ((le_max_right _ _).trans hn) _ ha
    have hpval := hpos ⟨(p.1.1, ((⌊p.1.2.1⌋ : ℤ) : ℝ), p.1.2.2.1, p.1.2.2.2), hst.le⟩
    exact (hgood hpval).trans (mul_le_mul_of_nonneg_right hk.le (by positivity))

end KPZErgodicity
