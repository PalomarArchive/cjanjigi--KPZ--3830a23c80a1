module

public import KPZErgodicity.Main.Shape.GreenShapeLowerTransfer
public import KPZErgodicity.Main.Shape.GreenRandomConnectorInterior
public import KPZErgodicity.Main.Shape.GreenRandomConnectorExterior
public import KPZErgodicity.Main.Shape.GreenMiddleLinearBound
public import KPZErgodicity.Main.Shape.GreenUpperConvolution

/-! Upper transfer estimates for `thm:Z-cont`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- The short-gap upper estimate follows from `green_short_gap_log_eventually_lt`,
including diagonal time (`Z-cont1`). -/
theorem green_shape_upper_short_gap_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ C : ℝ, 0 < C →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in atTop,
      ∀ p : ↥(greenExpandingBox C n), p.1.1.2.2.1 - p.1.1.1 ≤ 1 →
        greenShapeLogError ⟨Z ω, hz⟩ p.1 ≤ ε * (n : ℝ) := by
  -- The short-gap logarithm is controlled on one event for all boxes.
  filter_upwards [green_short_gap_log_eventually_lt P W hW Z hZ] with ω hω
  obtain ⟨hz, hlog⟩ := hω
  refine ⟨hz, fun C hC ε hε => ?_⟩
  have hnTop : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  -- Reserve half the tolerance for the bounded deterministic centering.
  filter_upwards [hlog C hC (ε / 2) (by positivity),
    hnTop.eventually (eventually_ge_atTop (1 / (12 * ε)))] with n hn hlarge
  intro p hgap
  have hl := (abs_lt.mp (hn p hgap)).2
  have hc := (div_le_iff₀ (show 0 < 12 * ε by positivity)).mp hlarge
  change Real.log (Z ω (p.1, 1)) +
    (p.1.1.2.2.1 - p.1.1.1) / 24 ≤ ε * (n : ℝ)
  nlinarith only [hl, hc, hgap]

/-- The upper half of `thm:Z-cont` follows from the upper-mesh controls and
the exterior estimate of `aux0001` for the actual Green connectors. -/
theorem green_shape_upper_transfer_of_exterior_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (hexterior : ∀ᵐ ω ∂P, ∀ (hz : green_positive (Z ω)),
      (∀ C M : ℝ, 0 < C → 0 < M → ∀ η : ℝ, 0 < η →
        (∀ᶠ n : ℕ+ in atTop, greenSourceGridError ⟨Z ω, hz⟩
          greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C M (1 / 4) n ≤
          ENNReal.ofReal η) ∧
        (∀ᶠ n : ℕ+ in atTop, greenTerminalGridError ⟨Z ω, hz⟩
          greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C M (1 / 4) n ≤
          ENNReal.ofReal η)) →
      ∀ C : ℝ, 0 < C → ∃ M : ℕ, 0 < M ∧ ∀ᶠ n : ℕ+ in atTop,
        ∀ s t x y : ℝ, |s| ≤ C * (n : ℝ) → |t| ≤ C * (n : ℝ) →
          |x| ≤ C * (n : ℝ) → |y| ≤ C * (n : ℝ) → 1 < t - s →
        let a : ℝ := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
        let b : ℝ := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
        ∀ (hsa : s < a) (hbt : b < t) (hab : a < b),
        (∫⁻ p in ⋃ ij : {ij : ℤ × ℤ // (M : ℝ) * (n : ℝ) <
            max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
          Set.Icc (ij.1.1 : ℝ) ((ij.1.1 : ℝ) + 1) ×ˢ
            Set.Icc (ij.1.2 : ℝ) ((ij.1.2 : ℝ) + 1),
          ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 b p.2 t y hbt *
            GreensCDRP.greenFunction (Z ω) 1 s x a p.1 hsa *
            GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) ∂(volume.prod volume)) ≤
          ENNReal.ofReal (Real.exp (-(y-x)^2/(2*(t-s))-(b-a)/24))) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
      (∀ C M : ℝ, 0 < C → 0 < M → ∀ η : ℝ, 0 < η →
        (∀ᶠ n : ℕ+ in atTop, greenSourceGridError ⟨Z ω, hz⟩
          greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C M (1 / 4) n ≤
          ENNReal.ofReal η) ∧
        (∀ᶠ n : ℕ+ in atTop, greenTerminalGridError ⟨Z ω, hz⟩
          greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C M (1 / 4) n ≤
          ENNReal.ofReal η)) →
      ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in atTop,
        ∀ p : ↥(greenExpandingBox C n), greenShapeLogError ⟨Z ω, hz⟩ p.1 ≤ ε * (n : ℝ) := by
  classical
  -- All random estimates and the Chapman–Kolmogorov law hold simultaneously.
  filter_upwards [green_shape_upper_short_gap_ae P W hW Z hZ,
    green_random_connector_interior_eventually_ae P W hW Z hZ,
    hexterior,
    GreensCDRP.greenFunction_chapman_kolmogorov Ω P W hW Z hZ] with ω hs hi he hck
  obtain ⟨hz, hs⟩ := hs
  refine ⟨hz, ?_⟩
  intro hgrid C hC ε hε
  obtain ⟨M, _, hN⟩ := he hz hgrid C hC
  have hsource : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ+ in atTop,
      greenSourceGridError ⟨Z ω, hz⟩ greenUpperTimeMesh greenUpperTimeMesh
        greenUpperSpaceMesh (C + M + 2) (M + 1) (1 / 4) n ≤ ENNReal.ofReal η := by
    intro η hη
    exact (hgrid (C + M + 2) (M + 1) (by positivity) (by positivity) η hη).1
  have hterminal : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ+ in atTop,
      greenTerminalGridError ⟨Z ω, hz⟩ greenUpperTimeMesh greenUpperTimeMesh
        greenUpperSpaceMesh (C + M + 2) (M + 1) (1 / 4) n ≤ ENNReal.ofReal η := by
    intro η hη
    exact (hgrid (C + M + 2) (M + 1) (by positivity) (by positivity) η hη).2
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnTop : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  obtain ⟨Nheat, hNheat⟩ := GreensCDRP.heat_log_window_recentering δ C 1 hδ hC (by norm_num)
  -- Reserve margins for the two-region sum, duration correction, and heat factor.
  filter_upwards [hs C hC ε hε, hi hz C M hC hsource hterminal (δ / 2) (by positivity),
    hN,
    hnTop.eventually (eventually_ge_atTop (1 / (6 * δ))),
    green_upper_interior_prefactor_eventually 2 (δ / 4) (by norm_num) (by positivity),
    eventually_ge_atTop (⟨Nheat + 1, by omega⟩ : ℕ+)]
    with n hshort hint hex hncor hcost hnheat
  intro p
  by_cases hg : p.1.1.2.2.1 - p.1.1.1 ≤ 1
  · exact hshort p hg
  push Not at hg
  rcases p with ⟨⟨⟨s, x, t, y⟩, hst⟩, hbox⟩
  change 1 < t - s at hg
  change s ≤ t at hst
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  have hsbox : |s| ≤ C * (n : ℝ) := abs_le.mpr hbox.2.1
  have htbox : |t| ≤ C * (n : ℝ) := abs_le.mpr hbox.2.2.1
  have hxbox : |x| ≤ C * (n : ℝ) := abs_le.mpr hbox.2.2.2.1
  have hybox : |y| ≤ C * (n : ℝ) := abs_le.mpr hbox.2.2.2.2
  -- Quarter-time cuts stay inside the enlarged mesh box.
  let a : ℝ := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
  let b : ℝ := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
  obtain ⟨_, _, has, htb, _, _, hgap, _⟩ := green_upper_time_rounding n s t hg
  have hsa : s < a := by dsimp [a]; linarith only [has.1]
  have hbt : b < t := by dsimp [b]; linarith only [htb.1]
  have hab : a < b := by dsimp [a, b, green_grid_gap] at *; linarith only [hgap.2]
  let I : Finset ℝ := (Finset.Icc (-((M * (n : ℕ) : ℕ) : ℤ))
    ((M * (n : ℕ) : ℕ) : ℤ)).image (fun k : ℤ => (k : ℝ))
  let A := ⋃ i ∈ I, ⋃ j ∈ I, (Set.Icc i (i + 1) ×ˢ Set.Icc j (j + 1))
  let B := ⋃ ij : {ij : ℤ × ℤ // (M : ℝ) * (n : ℝ) <
      max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
    Set.Icc (ij.1.1 : ℝ) ((ij.1.1 : ℝ) + 1) ×ˢ Set.Icc (ij.1.2 : ℝ) ((ij.1.2 : ℝ) + 1)
  let F := fun p : ℝ × ℝ => GreensCDRP.greenFunction (Z ω) 1 b p.2 t y hbt *
    GreensCDRP.greenFunction (Z ω) 1 s x a p.1 hsa *
    GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
  let G : ℝ := -(y - x)^2 / (2 * (t - s)) - (b - a) / 24
  have hA : (∫⁻ p in A, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤
      ENNReal.ofReal (Real.exp (G + (δ / 2) * (n : ℝ))) := by
    have h := (hint s t x y hsbox htbox hxbox hybox hg hsa hbt hab).2.2
    exact h
  have hB : (∫⁻ p in B, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤
      ENNReal.ofReal (Real.exp G) := by
    exact hex s t x y hsbox htbox hxbox hybox hg hsa hbt hab
  have htwo : (2 : ℝ) ≤ Real.exp ((δ / 4) * (n : ℝ)) := by
    have hn2 : (1 : ℝ) ≤ (n : ℝ)^2 := by nlinarith only [hn1]
    nlinarith only [hcost, hn2]
  have hcor : (t - s - (b - a)) / 24 ≤ (δ / 4) * (n : ℝ) := by
    change a - s ∈ Set.Icc (1 / 4) (1 / 2) at has
    change t - b ∈ Set.Icc (1 / 4) (1 / 2) at htb
    have hc := (div_le_iff₀ (show 0 < 6 * δ by positivity)).mp hncor
    nlinarith only [has.2, htb.2, hc]
  -- Combine the two region estimates on their common cutoff.
  have hfull : (∫⁻ p, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤
      ENNReal.ofReal (Real.exp (-(y - x)^2 / (2 * (t - s)) -
        (t - s) / 24 + δ * (n : ℝ))) := by
    calc
      _ = ∫⁻ p in A ∪ B, ENNReal.ofReal (F p) ∂(volume.prod volume) := by
        rw [show A ∪ B = Set.univ from green_upper_interior_exterior_cover M n, Measure.restrict_univ]
      _ ≤ (∫⁻ p in A, ENNReal.ofReal (F p) ∂(volume.prod volume)) +
          (∫⁻ p in B, ENNReal.ofReal (F p) ∂(volume.prod volume)) := lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (Real.exp (G + (δ / 2) * (n : ℝ))) +
          ENNReal.ofReal (Real.exp G) := add_le_add hA hB
      _ ≤ ENNReal.ofReal (2 * Real.exp (G + (δ / 2) * (n : ℝ))) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have hle : Real.exp G ≤ Real.exp (G + (δ / 2) * (n : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hδ, hn1])
        linarith only [hle]
      _ ≤ ENNReal.ofReal (Real.exp (G + (3 * δ / 4) * (n : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ Real.exp ((δ / 4) * (n : ℝ)) * Real.exp (G + (δ / 2) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        dsimp [G]
        linarith only [hcor]
  -- The exact two-cut identity supplies integrability and the full Green value.
  have hck' (c d e f v : ℝ) (hcv : c < v) (hve : v < e) := hck c d e f 1 v hcv hve
  obtain ⟨hFi, hFeq⟩ := green_two_cut_of_chapman_kolmogorov (Z ω) hz s a b t x y hsa hab hbt hck'
  have hFpos (p : ℝ × ℝ) : 0 ≤ F p := by
    dsimp [F, GreensCDRP.greenFunction, GreensCDRP.normalizedGreen]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hbt) _).le
        (hz ⟨(b,p.2,t,y), hbt.le⟩).le)
      (mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hsa) _).le
        (hz ⟨(s,x,a,p.1), hsa.le⟩).le))
      (mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _).le
        (hz ⟨(a,p.1,b,p.2), hab.le⟩).le)
  -- The connector product agrees with the CK ordering by commutativity.
  have hFi' : Integrable F (volume.prod volume) := by
    convert hFi using 1; ext p; dsimp [F]; ring
  have hFeq' : GreensCDRP.greenFunction (Z ω) 1 s x t y (hsa.trans (hab.trans hbt)) =
      ∫ p, F p ∂(volume.prod volume) := by
    convert hFeq using 1; congr 1; ext p; dsimp [F]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hFi' (Filter.Eventually.of_forall hFpos), ← hFeq'] at hfull
  have hgreen := (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).1 hfull
  have hpos : 0 < GreensCDRP.greenFunction (Z ω) 1 s x t y (hsa.trans (hab.trans hbt)) :=
    mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr (hsa.trans (hab.trans hbt))) _)
      (hz ⟨(s,x,t,y), hst⟩)
  have hlog := Real.log_le_log hpos hgreen
  rw [Real.log_exp] at hlog
  have hduration : t - s ≤ 2 * C * (n : ℝ) := by linarith only [(abs_le.mp hsbox).1, (abs_le.mp htbox).2]
  have hnheat' : Nheat ≤ (n : ℕ) := by change Nheat + 1 ≤ (n : ℕ) at hnheat; omega
  have hheat := hNheat n hnheat' ⟨t - s, by change 0 < t - s; linarith only [hg]⟩ hg.le hduration
  -- Separate the Gaussian displacement and absorb the diagonal heat logarithm.
  have hheatpos := GreensCDRP.HeatKernel.heat_pos (show 0 < t - s by linarith only [hg]) (y - x)
  have hnormpos := hz ⟨(s,x,t,y), hst⟩
  change 0 < GreensCDRP.normalizedGreen (Z ω) 1 s x t y hst at hnormpos
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * (t - s)) := Real.sqrt_pos.2 (by positivity)
  have hlogheat : Real.log (GreensCDRP.heat (t - s) (y - x)) =
      Real.log (GreensCDRP.heat (t - s) 0) - (y - x)^2 / (2 * (t - s)) := by
    rw [GreensCDRP.heat, GreensCDRP.heat]
    simp only [Set.indicator_of_mem (show t - s ∈ Set.Ioi (0 : ℝ) by change 0 < t - s; linarith only [hg]),
      mul_one,
      Real.log_mul (inv_ne_zero hsqrt.ne') (Real.exp_ne_zero _), Real.log_exp]
    ring_nf
  change Real.log (GreensCDRP.heat (t - s) (y - x) *
    GreensCDRP.normalizedGreen (Z ω) 1 s x t y hst) ≤ _ at hlog
  rw [Real.log_mul hheatpos.ne' hnormpos.ne', hlogheat] at hlog
  change Real.log (GreensCDRP.normalizedGreen (Z ω) 1 s x t y hst) + (t - s) / 24 ≤ ε * (n : ℝ)
  rw [neg_div] at hlog
  have hh := (abs_le.mp hheat).1
  dsimp [δ] at *
  have hbudget : ε / 2 * (n : ℝ) + ε / 2 * (n : ℝ) = ε * (n : ℝ) := by ring
  linarith only [hlog, hh, hbudget]

/-- The upper half of `thm:Z-cont` follows from the literal upper-mesh source
and terminal grid estimates, with the actual Green connectors. -/
theorem green_shape_upper_transfer_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
      (∀ C M : ℝ, 0 < C → 0 < M → ∀ η : ℝ, 0 < η →
        (∀ᶠ n : ℕ+ in atTop, greenSourceGridError ⟨Z ω, hz⟩
          greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C M (1 / 4) n ≤
          ENNReal.ofReal η) ∧
        (∀ᶠ n : ℕ+ in atTop, greenTerminalGridError ⟨Z ω, hz⟩
          greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh C M (1 / 4) n ≤
          ENNReal.ofReal η)) →
      ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in atTop,
        ∀ p : ↥(greenExpandingBox C n), greenShapeLogError ⟨Z ω, hz⟩ p.1 ≤ ε * (n : ℝ) := by
  classical
  apply green_shape_upper_transfer_of_exterior_ae P W hW Z hZ
  -- The fixed-box grid bounds supply the middle linear envelope.
  filter_upwards [green_middle_linear_bound_ae P W hW Z hZ,
    green_upper_random_connector_exterior_ae P W hW Z hZ] with ω hm he
  intro hz hgrid C hC
  obtain ⟨M, hM⟩ := exists_nat_ge (8 * (C + 1))
  have hMpos : 0 < M := by exact_mod_cast (show (0 : ℝ) < M by nlinarith only [hC, hM])
  obtain ⟨hsrc1, hterm1⟩ := hgrid 1 1 (by norm_num) (by norm_num) 1 (by norm_num)
  obtain ⟨K, hK, hlinear⟩ := hm hz hsrc1 hterm1 (C + 1) (by linarith)
  obtain ⟨N, hN⟩ := he C K hC.le hK
  refine ⟨M, hMpos, ?_⟩
  have hnTop : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  filter_upwards [hnTop.eventually (eventually_ge_atTop N)] with n hnN
  intro s t x y hsbox htbox hxbox hybox hg
  dsimp only
  intro hsa hbt hab
  let a : ℝ := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
  let b : ℝ := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  -- Quarter-grid rounding keeps the middle endpoints in the enlarged box.
  obtain ⟨ha, hb, has, htb, _, _, hgap, _⟩ := green_upper_time_rounding n s t hg
  have haB : |a| ≤ (C + 1) * (n : ℝ) := by
    apply abs_le.mpr
    have h := abs_le.mp hsbox
    dsimp [a] at *
    constructor <;> nlinarith only [h.1, h.2, has.1, has.2, hn1]
  have hbB : |b| ≤ (C + 1) * (n : ℝ) := by
    apply abs_le.mpr
    have h := abs_le.mp htbox
    dsimp [b] at *
    constructor <;> nlinarith only [h.1, h.2, htb.1, htb.2, hn1]
  have hlin (u v : ℝ) : |Real.log (GreensCDRP.greenFunction (Z ω) 1 a u b v hab) -
      (-1 / 24 : ℝ) * (b - a) + (v - u)^2 / (2 * (b - a))| ≤
        K * ((n : ℝ) + |u| + |v| + 1) := by
    have h := hlinear n a b u v hab ha hb hgap.2 haB hbB
    convert h using 1; ring_nf
  have hcut : 8 * (C + 1) * (n : ℝ) ≤ (M : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hM (by positivity)
  -- Apply the accepted pathwise exterior bound to these endpoints.
  have h := hN (n : ℝ) s a b t x y (-1 / 24) ((M : ℝ) * (n : ℝ))
    hnN hn1 hsbox htbox hxbox hybox hg.le has htb hgap.2 hsa hab hbt hcut hlin
  convert h using 2
  dsimp [a, b]
  ring_nf

end KPZErgodicity

end
