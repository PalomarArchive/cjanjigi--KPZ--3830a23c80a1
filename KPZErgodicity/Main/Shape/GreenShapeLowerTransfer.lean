module

public import KPZErgodicity.Main.Shape.GreenShapeLowerCK
public import KPZErgodicity.Main.Shape.GreenShortGap
public import KPZErgodicity.Main.Shape.GreenGridCorner
public import KPZErgodicity.Frozen.Main.GreenShape.GreenShapeLogError
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenSourceGridError
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenTerminalGridError

/-! Lower transfer estimates for `thm:Z-cont`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

/-- The short-gap lower bound follows from `green_short_gap_log_eventually_lt`,
including the diagonal (`Z-cont1`). -/
theorem green_shape_lower_short_gap_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ C : ℝ, 0 < C →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in atTop,
      ∀ p : ↥(greenExpandingBox C n), p.1.1.2.2.1 - p.1.1.1 ≤ 1 →
        -ε * (n : ℝ) ≤ greenShapeLogError ⟨Z ω, hz⟩ p.1 := by
  -- The same event covers every box, threshold, and bounded duration.
  filter_upwards [green_short_gap_log_eventually_lt P W hW Z hZ] with ω hω
  obtain ⟨hz, hlog⟩ := hω
  refine ⟨hz, fun C hC ε hε => ?_⟩
  filter_upwards [hlog C hC ε hε] with n hn
  intro p hgap
  have hl := (abs_lt.mp (hn p hgap)).1
  have hd : 0 ≤ p.1.1.2.2.1 - p.1.1.1 := sub_nonneg.mpr p.1.2
  -- The shape centering is nonnegative on the time-ordered carrier.
  change -ε * (n : ℝ) ≤ Real.log (Z ω (p.1, 1)) +
    (p.1.1.2.2.1 - p.1.1.1) / 24
  linarith only [hl, hd]

/-- A point in the source grid is controlled by the literal normalized supremum
`greenSourceGridError` (`thm:Z-cont`, `Z-cont2`). -/
theorem green_source_grid_error_pointwise
    (z : PositiveGreenFunction) (S T V : ℕ+ → Set ℝ) (C M δ : ℝ)
    (n : ℕ+) (ε : ℝ) (hε : 0 ≤ ε)
    (h : greenSourceGridError z S T V C M δ n ≤ ENNReal.ofReal ε)
    (p : ↥(greenSourceGridBox S T V C M δ n)) :
    |greenGridLogError z p.1| ≤ ε * (n : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  -- A summand lies below the supremum, including its normalization.
  have hp : ENNReal.ofReal ((n : ℝ)⁻¹) *
      ENNReal.ofReal |greenGridLogError z p.1| ≤ ENNReal.ofReal ε :=
    (mul_le_mul_right (le_iSup (fun p : ↥(greenSourceGridBox S T V C M δ n) =>
      ENNReal.ofReal |greenGridLogError z p.1|) p) _).trans h
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hn.le)] at hp
  have hp' := (ENNReal.ofReal_le_ofReal_iff hε).1 hp
  apply (div_le_iff₀ hn).1
  simpa only [div_eq_mul_inv, mul_comm] using hp'

/-- A point in the terminal grid is controlled by the literal normalized supremum
`greenTerminalGridError` (`thm:Z-cont`, `Z-cont2`). -/
theorem green_terminal_grid_error_pointwise
    (z : PositiveGreenFunction) (S T V : ℕ+ → Set ℝ) (C M δ : ℝ)
    (n : ℕ+) (ε : ℝ) (hε : 0 ≤ ε)
    (h : greenTerminalGridError z S T V C M δ n ≤ ENNReal.ofReal ε)
    (p : ↥(greenTerminalGridBox S T V C M δ n)) :
    |greenGridLogError z p.1| ≤ ε * (n : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  -- A summand lies below the supremum, including its normalization.
  have hp : ENNReal.ofReal ((n : ℝ)⁻¹) *
      ENNReal.ofReal |greenGridLogError z p.1| ≤ ENNReal.ofReal ε :=
    (mul_le_mul_right (le_iSup (fun p : ↥(greenTerminalGridBox S T V C M δ n) =>
      ENNReal.ofReal |greenGridLogError z p.1|) p) _).trans h
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hn.le)] at hp
  have hp' := (ENNReal.ofReal_le_ofReal_iff hε).1 hp
  apply (div_le_iff₀ hn).1
  simpa only [div_eq_mul_inv, mul_comm] using hp'

private theorem lower_centered_eq_shape_add_heat (z : PositiveGreenFunction)
    (s x t y : ℝ) (hst : s < t) :
    Real.log (GreensCDRP.greenFunction z.1 1 s x t y hst) + (t - s) / 24 +
      (y - x) ^ 2 / (2 * (t - s)) =
      greenShapeLogError z ⟨(s, x, t, y), hst.le⟩ +
        Real.log (GreensCDRP.heat (t - s) 0) := by
  have hd : 0 < t - s := sub_pos.mpr hst
  have hp : 0 < GreensCDRP.normalizedGreen z.1 1 s x t y hst.le :=
    z.2 ⟨(s, x, t, y), hst.le⟩
  have hh : 0 < GreensCDRP.heat (t - s) (y - x) :=
    GreensCDRP.HeatKernel.heat_pos hd _
  have hs : 0 < Real.sqrt (2 * Real.pi * (t - s)) := Real.sqrt_pos.2 (by positivity)
  -- Separate the Gaussian displacement and use the accepted diagonal identity.
  have hlog : Real.log (GreensCDRP.heat (t - s) (y - x)) =
      -Real.log (Real.sqrt (2 * Real.pi * (t - s))) - (y - x) ^ 2 / (2 * (t - s)) := by
    rw [GreensCDRP.heat]
    simp only [Set.indicator_of_mem (show t - s ∈ Set.Ioi (0 : ℝ) from hd), mul_one,
      Real.log_mul (inv_ne_zero hs.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
    ring
  change Real.log (GreensCDRP.heat (t - s) (y - x) *
    GreensCDRP.normalizedGreen z.1 1 s x t y hst.le) + (t - s) / 24 +
    (y - x) ^ 2 / (2 * (t - s)) =
    (Real.log (GreensCDRP.normalizedGreen z.1 1 s x t y hst.le) + (t - s) / 24) + _
  rw [Real.log_mul hh.ne' hp.ne', hlog, GreensCDRP.log_heat_zero hd,
    Real.log_sqrt (by positivity : 0 ≤ 2 * Real.pi * (t - s)),
    Real.log_mul (by positivity : 2 * Real.pi ≠ 0) hd.ne']
  ring

/-- The rounded slices are bounded by the literal source and terminal grid
errors through `green_lower_slices_mem_grid` (`aux569`, `aux580`). -/
theorem green_lower_slice_grid_bounds
    (z : PositiveGreenFunction) (C : ℝ) (n : ℕ+) (s x t y : ℝ)
    (hbox : (s, x, t, y) ∈ GreensCDRP.timeSpaceBox (C * (n : ℝ)) (C * (n : ℝ)))
    (hst : 1 < t - s) (hn8 : (8 : ℝ) ≤ (n : ℝ) ^ 2)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hs : greenSourceGridError z greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh
      (C + 2) (C + 2) (1 / 2) n ≤ ENNReal.ofReal ε)
    (ht : greenTerminalGridError z greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh
      (C + 2) (C + 2) (1 / 2) n ≤ ENNReal.ofReal ε) :
    let r := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let q := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let a := (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ)
    let c := (⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ)
    ∀ (hrq : r < q) (u w : ℝ), u ∈ Set.Icc a (a + 1 / (n : ℝ)) →
      w ∈ Set.Icc c (c + 1 / (n : ℝ)) →
      |greenGridLogError z ⟨(r, a, q, w), hrq⟩| ≤ ε * (n : ℝ) ∧
      |greenGridLogError z ⟨(r, u, q, c), hrq⟩| ≤ ε * (n : ℝ) := by
  dsimp only
  intro hrq u w hu hw
  -- Membership identifies each endpoint slice with its accepted grid carrier.
  obtain ⟨hsource, hterminal, _⟩ :=
    green_lower_slices_mem_grid C n s x t y hbox hst hn8 hrq u w hu hw
  exact ⟨green_source_grid_error_pointwise z _ _ _ _ _ _ n ε hε hs ⟨_, hsource⟩,
    green_terminal_grid_error_pointwise z _ _ _ _ _ _ n ε hε ht ⟨_, hterminal⟩⟩

/-- The two rounded connectors lie in the enlarged expanding box and have
duration at most one, by `green_lower_time_rounding` and
`green_lower_spatial_cells` (`aux569`). -/
theorem green_lower_connectors_mem_box
    (C : ℝ) (n : ℕ+) (s x t y : ℝ)
    (hbox : (s, x, t, y) ∈ GreensCDRP.timeSpaceBox (C * (n : ℝ)) (C * (n : ℝ)))
    (hst : 1 < t - s) (hn8 : (8 : ℝ) ≤ (n : ℝ) ^ 2) :
    let r := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let q := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let a := (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ)
    let c := (⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ)
    ∀ u ∈ Set.Icc a (a + 1 / (n : ℝ)),
    ∀ w ∈ Set.Icc c (c + 1 / (n : ℝ)),
      (s, x, r, u) ∈ GreensCDRP.timeSpaceBox ((C + 2) * (n : ℝ)) ((C + 2) * (n : ℝ)) ∧
      (q, w, t, y) ∈ GreensCDRP.timeSpaceBox ((C + 2) * (n : ℝ)) ((C + 2) * (n : ℝ)) ∧
      r - s ≤ 1 ∧ t - q ≤ 1 := by
  dsimp only
  intro u hu w hw
  obtain ⟨_, _, hs, ht, hgap, _⟩ := green_lower_time_rounding n s t hst hn8
  obtain ⟨_, _, hx, hy⟩ := green_lower_spatial_cells n x y
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hsml : 1 / (n : ℝ) ≤ 1 := (div_le_iff₀ hn0).2 (by linarith only [hn])
  have hgapsml : 2 / (n : ℝ) ^ 2 ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).2 (by linarith only [hn8])
  have hpos : 0 < 1 / (n : ℝ) ^ 2 := by positivity
  have hsr : s ≤ (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2 := by
    linarith only [hs.1, hpos]
  have hqt : (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2 ≤ t := by
    linarith only [ht.1, hpos]
  have hrq : (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2 ≤
      (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2 := by
    dsimp [green_grid_gap] at hgap
    linarith only [hgap.2]
  -- The rounded times remain between the original endpoints.
  have hsbox := hbox.2.1
  have htbox := hbox.2.2.1
  have hxbox := hbox.2.2.2.1
  have hybox := hbox.2.2.2.2
  simp only [GreensCDRP.timeSpaceBox, GreensCDRP.timeOrderedQuadruples,
    Set.mem_ofPred_eq, Set.mem_Icc]
  repeat' constructor
  all_goals linarith only [hsbox.1, hsbox.2, htbox.1, htbox.2, hxbox.1, hxbox.2,
    hybox.1, hybox.2, hx.1, hx.2, hy.1, hy.2, hu.1, hu.2, hw.1, hw.2,
    hsr, hqt, hrq, hn, hsml, hs.2, ht.2, hgapsml]

/-- On the event of `green_short_gap_log_eventually_lt`, both rounded
connectors obey its uniform logarithmic estimate (`aux569`). -/
theorem green_lower_connector_log_bounds_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ _hz : green_positive (Z ω), ∀ C : ℝ, 0 < C →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in atTop,
    ∀ s x t y : ℝ,
    (s, x, t, y) ∈ GreensCDRP.timeSpaceBox (C * (n : ℝ)) (C * (n : ℝ)) →
    1 < t - s → (8 : ℝ) ≤ (n : ℝ) ^ 2 →
    let r := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let q := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let a := (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ)
    let c := (⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ)
    ∀ (hsr : s < r) (hqt : q < t),
    ∀ u ∈ Set.Icc a (a + 1 / (n : ℝ)),
    ∀ w ∈ Set.Icc c (c + 1 / (n : ℝ)),
      |Real.log (GreensCDRP.normalizedGreen (Z ω) 1 s x r u hsr.le)| < ε * (n : ℝ) ∧
      |Real.log (GreensCDRP.normalizedGreen (Z ω) 1 q w t y hqt.le)| < ε * (n : ℝ) := by
  -- Fix the one short-gap event before choosing the box and threshold.
  filter_upwards [green_short_gap_log_eventually_lt P W hW Z hZ] with ω hω
  obtain ⟨hz, hlog⟩ := hω
  refine ⟨hz, fun C hC ε hε => ?_⟩
  filter_upwards [hlog (C + 2) (by linarith) ε hε] with n hn
  intro s x t y hbox hst hn8
  dsimp only
  intro hsr hqt u hu w hw
  -- Both connector points are in the enlarged box and satisfy its gap guard.
  obtain ⟨hleft, hright, hleftgap, hrightgap⟩ :=
    green_lower_connectors_mem_box C n s x t y hbox hst hn8 u hu w hw
  exact ⟨hn ⟨⟨_, hsr.le⟩, hleft⟩ hleftgap,
    hn ⟨⟨_, hqt.le⟩, hright⟩ hrightgap⟩

/-- Both rounded endpoints give the exact lower-mesh corner in the enlarged
box, by `green_lower_rounded_triple` (`aux569`, `aux580`). -/
theorem green_lower_rounded_corner_mem
    (C : ℝ) (n : ℕ+) (s x t y : ℝ)
    (hbox : (s, x, t, y) ∈ GreensCDRP.timeSpaceBox (C * (n : ℝ)) (C * (n : ℝ)))
    (hst : 1 < t - s) (hn8 : (8 : ℝ) ≤ (n : ℝ) ^ 2) :
    ((↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2,
      (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ),
      (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2,
      (⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ)) ∈
      greenGridCorners greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh
        (C + 2) (1 / 2) n := by
  have hn : 0 ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le (n : ℕ)
  have hwide {v : ℝ} (hv : v ∈ Set.Icc (-(C * (n : ℝ))) (C * (n : ℝ))) :
      v ∈ Set.Icc (-(C + 2) * (n : ℝ)) ((C + 2) * (n : ℝ)) := by
    constructor <;> linarith only [hv.1, hv.2, hn]
  -- Apply the same triple construction to both spatial endpoints.
  exact ⟨green_lower_rounded_triple (C + 2) n s t x (hwide hbox.2.1)
      (hwide hbox.2.2.1) (hwide hbox.2.2.2.1) hst hn8,
    green_lower_rounded_triple (C + 2) n s t y (hwide hbox.2.1)
      (hwide hbox.2.2.1) (hwide hbox.2.2.2.2) hst hn8⟩

/-- The two connector suprema in `green_lower_interpolation_ae` inherit
the uniform short-gap estimate (`aux569`). -/
theorem green_lower_connector_sup_bounds_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ _hz : green_positive (Z ω), ∀ C : ℝ, 0 < C →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in atTop,
    ∀ s x t y : ℝ,
    (s, x, t, y) ∈ GreensCDRP.timeSpaceBox (C * (n : ℝ)) (C * (n : ℝ)) →
    1 < t - s → (8 : ℝ) ≤ (n : ℝ) ^ 2 →
    let r := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let q := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let a := (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ)
    let c := (⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ)
    ∀ (hsr : s < r) (hqt : q < t),
      sSup ((fun u => |Real.log (GreensCDRP.normalizedGreen (Z ω) 1 s x r u hsr.le)|) ''
        Set.Icc a (a + 1 / (n : ℝ))) ≤ ε * (n : ℝ) ∧
      sSup ((fun w => |Real.log (GreensCDRP.normalizedGreen (Z ω) 1 q w t y hqt.le)|) ''
        Set.Icc c (c + 1 / (n : ℝ))) ≤ ε * (n : ℝ) := by
  filter_upwards [green_lower_connector_log_bounds_ae P W hW Z hZ] with ω hω
  obtain ⟨hz, hlog⟩ := hω
  refine ⟨hz, fun C hC ε hε => ?_⟩
  filter_upwards [hlog C hC ε hε] with n hn
  intro s x t y hbox hst hn8
  dsimp only
  intro hsr hqt
  obtain ⟨_, _, hx, hy⟩ := green_lower_spatial_cells n x y
  have hpoint := hn s x t y hbox hst hn8 hsr hqt
  -- Each interval is nonempty because it contains its original endpoint.
  constructor
  · apply csSup_le ⟨_, Set.mem_image_of_mem _ hx⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (hpoint u hu y hy).1.le
  · apply csSup_le ⟨_, Set.mem_image_of_mem _ hy⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (hpoint x hx w hw).2.le

/-- The literal grid errors bound the compact slice suprema in
`green_lower_interpolation_ae` (`aux569`, `aux580`). -/
theorem green_lower_slice_sup_bounds
    (z : PositiveGreenFunction) (C : ℝ) (n : ℕ+) (s x t y : ℝ)
    (hbox : (s, x, t, y) ∈ GreensCDRP.timeSpaceBox (C * (n : ℝ)) (C * (n : ℝ)))
    (hst : 1 < t - s) (hn8 : (8 : ℝ) ≤ (n : ℝ) ^ 2)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hs : greenSourceGridError z greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh
      (C + 2) (C + 2) (1 / 2) n ≤ ENNReal.ofReal ε)
    (ht : greenTerminalGridError z greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh
      (C + 2) (C + 2) (1 / 2) n ≤ ENNReal.ofReal ε) :
    let r := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let q := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let a := (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ)
    let c := (⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ)
    ∀ (hrq : r < q),
      sSup ((fun w => |greenGridLogError z ⟨(r, a, q, w), hrq⟩|) ''
        Set.Icc c (c + 1 / (n : ℝ))) ≤ ε * (n : ℝ) ∧
      sSup ((fun u => |greenGridLogError z ⟨(r, u, q, c), hrq⟩|) ''
        Set.Icc a (a + 1 / (n : ℝ))) ≤ ε * (n : ℝ) := by
  dsimp only
  intro hrq
  obtain ⟨_, _, hx, hy⟩ := green_lower_spatial_cells n x y
  have hp := green_lower_slice_grid_bounds z C n s x t y hbox hst hn8 ε hε hs ht hrq
  -- Each cell contains its original spatial endpoint.
  constructor
  · apply csSup_le ⟨_, Set.mem_image_of_mem _ hy⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (hp x w hx hw).1
  · apply csSup_le ⟨_, Set.mem_image_of_mem _ hx⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (hp u y hu hy).2

private theorem lower_cost_eventually (C η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ+ in atTop,
      (10 + 8 * C + 16 * C ^ 2) + 2 * Real.log (n : ℝ) +
        4 * |(-1 / 24 : ℝ)| / (n : ℝ) ^ 2 ≤ η * (n : ℝ) := by
  have hn : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  -- Absorb the constants and use sublinearity of the logarithm.
  let K := 11 + 8 * C + 16 * C ^ 2
  filter_upwards [hn.eventually (eventually_ge_atTop (K / (η / 2))),
    hn.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < η / 4 by positivity))]
    with n hK hlog
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hK' := (div_le_iff₀ (show 0 < η / 2 by positivity)).1 hK
  have hlog' : Real.log (n : ℝ) ≤ (η / 4) * (n : ℝ) := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hn0.le,
      abs_of_nonneg (Real.log_nonneg hn1)] using hlog
  have hα : 4 * |(-1 / 24 : ℝ)| / (n : ℝ) ^ 2 ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).2
    norm_num
    nlinarith only [hn1]
  dsimp [K] at hK'
  linarith only [hK', hlog', hα, Real.log_nonneg hn1]

/-- The lower half of thm:Z-cont follows from the lower-mesh slice limits
and centered corner control via green_lower_interpolation_ae and
green_short_gap_log_eventually_lt. -/
theorem green_shape_lower_transfer_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
      (∀ D : ℝ, 0 < D →
        Tendsto (greenSourceGridError ⟨Z ω, hz⟩ greenLowerTimeMesh greenLowerTimeMesh
          greenLowerSpaceMesh D D (1 / 2)) atTop (𝓝 0) ∧
        Tendsto (greenTerminalGridError ⟨Z ω, hz⟩ greenLowerTimeMesh greenLowerTimeMesh
          greenLowerSpaceMesh D D (1 / 2)) atTop (𝓝 0)) →
      (∀ D : ℝ, 0 < D → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ+ in atTop,
        ∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples,
          p.1 ∈ greenGridCorners greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh
            D (1 / 2) n →
          |greenGridLogError ⟨Z ω, hz⟩ p| ≤ η * (n : ℝ)) →
      ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in atTop,
        ∀ p : ↥(greenExpandingBox C n), -ε * (n : ℝ) ≤ greenShapeLogError ⟨Z ω, hz⟩ p.1 := by
  -- Choose a common positive sample before the radii and tolerances.
  filter_upwards [green_shape_lower_short_gap_ae P W hW Z hZ,
    green_lower_connector_sup_bounds_ae P W hW Z hZ,
    green_lower_interpolation_ae P W hW Z hZ] with ω hshort hconn hinterp
  obtain ⟨hz, hshort⟩ := hshort
  obtain ⟨_, hconn⟩ := hconn
  obtain ⟨_, hinterp⟩ := hinterp
  refine ⟨hz, ?_⟩
  intro hgrid hcorn C hC ε hε
  let η := ε / 7
  have hη : 0 < η := by dsimp [η]; positivity
  have hD : 0 < C + 2 := by linarith only [hC]
  have hη' : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη
  obtain ⟨hsrc, hterm⟩ := hgrid (C + 2) hD
  have hnTop : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  obtain ⟨Nheat, hNheat⟩ := GreensCDRP.heat_log_window_recentering η C 1 hη hC (by norm_num)
  -- Make the five random errors and the deterministic cost small uniformly.
  filter_upwards [hshort C hC ε hε, hconn C hC η hη,
    hsrc.eventually_le_const hη', hterm.eventually_le_const hη',
    hcorn (C + 2) hD η hη, lower_cost_eventually C η hη,
    green_lower_connector_prefactor_eventually,
    eventually_ge_atTop (⟨Nheat + 1, by omega⟩ : ℕ+),
    hnTop.eventually (eventually_ge_atTop (8 : ℝ))]
    with n hshortn hconnn hsrcn htermn hcornn hcost hpre hnheat hnlarge
  intro p
  by_cases hg : p.1.1.2.2.1 - p.1.1.1 ≤ 1
  · exact hshortn p hg
  push Not at hg
  rcases p with ⟨⟨⟨s, x, t, y⟩, _⟩, hbox⟩
  change 1 < t - s at hg
  have hn8 : (8 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hnlarge]
  let r := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
  let q := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
  let a := (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ)
  let c := (⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ)
  -- Rounding gives the strict time guards and exact corner membership.
  obtain ⟨_, _, hs, ht, hmid, _⟩ := green_lower_time_rounding n s t hg hn8
  have hsmall : 0 < 1 / (n : ℝ) ^ 2 := by positivity
  have hsr : s < r := by dsimp [r]; linarith only [hs.1, hsmall]
  have hqt : q < t := by dsimp [q]; linarith only [ht.1, hsmall]
  have hrq : r < q := by
    dsimp [green_grid_gap] at hmid
    dsimp [r, q]
    linarith only [hmid.2]
  let z : PositiveGreenFunction := ⟨Z ω, hz⟩
  obtain ⟨hL, hR⟩ := hconnn s x t y hbox hg hn8 hsr hqt
  obtain ⟨hA, hB⟩ := green_lower_slice_sup_bounds z C n s x t y hbox hg hn8
    η hη.le hsrcn htermn hrq
  have hcorner := hcornn ⟨(r, a, q, c), hrq⟩
    (green_lower_rounded_corner_mem C n s x t y hbox hg hn8)
  -- Specialize the interpolation centering and identify the literal grid errors.
  have halpha (b d : ℝ) : b - (-1 / 24) * d = b + d / 24 := by ring
  have hI := hinterp C n s x t y (-1 / 24) hC hbox hg hn8 hpre hsr hrq hqt
  dsimp only at hI hL hR hA hB
  simp only [halpha] at hI
  dsimp only [greenGridLogError, z] at hA hB hcorner
  have hduration : t - s ≤ 2 * C * (n : ℝ) := by
    have hsbox := hbox.2.1.1
    have htbox := hbox.2.2.1.2
    linarith only [hsbox, htbox]
  have hnheat' : Nheat ≤ (n : ℕ) := by
    change Nheat + 1 ≤ (n : ℕ) at hnheat
    omega
  -- Control the actual heat correction separately from the interpolation costs.
  have hheat := hNheat n hnheat' ⟨t - s, show 0 < t - s by linarith only [hg]⟩ hg.le hduration
  have hshape := lower_centered_eq_shape_add_heat z s x t y (hsr.trans (hrq.trans hqt))
  dsimp [z] at hshape
  change -ε * (n : ℝ) ≤ greenShapeLogError ⟨Z ω, hz⟩ ⟨(s, x, t, y), _⟩
  have hbudget : 7 * (η * (n : ℝ)) = ε * (n : ℝ) := by dsimp [η]; ring
  have hheat' := (abs_le.mp hheat).2
  linarith only [hI, hL, hR, hA, hB, hcorner, hcost, hheat', hshape, hbudget]

end KPZErgodicity

end
