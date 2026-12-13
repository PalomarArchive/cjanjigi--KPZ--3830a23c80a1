module

public import KPZErgodicity.Main.Shape.GreenGridCenteredAssembly
public import KPZErgodicity.Main.Shape.GreenShapeMesh
public import KPZErgodicity.Main.Green.GreenRateHeatIntegral
public import KPZErgodicity.Main.Green.GreenRateExpectationTransfer
public import KPZErgodicity.Main.Provider.StationaryMean.StationaryBrownianMean
public import PathLaws.Brownian.DriftedLawsExistence

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace KPZErgodicity

/-- Integer durations and arbitrary source points in the scale box lie in the
terminal grid, using `greenTerminalGridBox` and the upper meshes (`Z-cont2`). -/
theorem green_rate_terminal_grid_mem (N : ℕ+) (n : ℕ) (y : ℝ)
    (hd : (n : ℝ) + 1 ≤ (N : ℝ)) (hy : |y| ≤ (N : ℝ)) :
    (⟨(0, y, (n : ℝ) + 1, 0), by change (0 : ℝ) < (n : ℝ) + 1; positivity⟩ :
      ↥GreensCDRP.strictTimeOrderedQuadruples) ∈
      greenTerminalGridBox greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh
        1 1 (1 / 4) N := by
  -- Zero and the integer duration belong to the fixed quarter-time mesh.
  have ht0 : (0 : ℝ) ∈ greenUpperTimeMesh N := ⟨0, by norm_num⟩
  have htd : (n : ℝ) + 1 ∈ greenUpperTimeMesh N := by
    refine ⟨4 * ((n : ℤ) + 1), ?_⟩
    push_cast
    ring
  have hx0 : (0 : ℝ) ∈ greenUpperSpaceMesh N := ⟨0, by norm_num⟩
  have hd0 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hN : (0 : ℝ) ≤ N := by exact_mod_cast N.pos.le
  -- The duration, terminal point, and free source point meet the box bounds.
  change (0 : ℝ) ∈ greenUpperTimeMesh N ∧
    (n : ℝ) + 1 ∈ greenUpperTimeMesh N ∧ (0 : ℝ) ∈ greenUpperSpaceMesh N ∧ _
  refine ⟨ht0, htd, hx0, ?_, ?_, ?_⟩
  · change (0 : ℝ) < (n : ℝ) + 1 ∧ _
    refine ⟨by positivity, ?_, ?_, ?_, ?_⟩ <;> simp only [one_mul, sub_zero, Set.mem_Icc]
    · constructor <;> linarith
    · constructor <;> linarith
    · constructor <;> linarith
    · linarith
  · change 0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ (n : ℝ) + 1 - 0
    constructor <;> linarith
  · simpa only [one_mul] using hy

/-- A point in the terminal grid is bounded by the unknown-centered supremum
`greenTerminalCenteredGridError` (`lm:Z-grid`). -/
theorem green_terminal_centered_grid_error_pointwise
    (z : PositiveGreenFunction) (a : ℝ) (S T V : ℕ+ → Set ℝ) (C M δ : ℝ)
    (N : ℕ+) (ε : ℝ) (hε : 0 ≤ ε)
    (h : greenTerminalCenteredGridError z a S T V C M δ N ≤ ENNReal.ofReal ε)
    (p : ↥(greenTerminalGridBox S T V C M δ N)) :
    |greenGridLogError z p.1 - (a + 1 / 24) * (p.1.1.2.2.1 - p.1.1.1)| ≤
      ε * (N : ℝ) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.pos
  -- Each summand is bounded by the scaled supremum.
  have hp : ENNReal.ofReal ((N : ℝ)⁻¹) *
      ENNReal.ofReal |greenGridLogError z p.1 -
        (a + 1 / 24) * (p.1.1.2.2.1 - p.1.1.1)| ≤ ENNReal.ofReal ε :=
    (mul_le_mul_right (le_iSup (fun p : ↥(greenTerminalGridBox S T V C M δ N) =>
      ENNReal.ofReal |greenGridLogError z p.1 -
        (a + 1 / 24) * (p.1.1.2.2.1 - p.1.1.1)|) p) _).trans h
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hN.le)] at hp
  have hp' := (ENNReal.ofReal_le_ofReal_iff hε).1 hp
  apply (div_le_iff₀ hN).1
  simpa only [div_eq_mul_inv, mul_comm] using hp'

/-- The centered grid error equals the normalized logarithm plus the diagonal
heat logarithm, as in `green_unknown_centered_grid_control` (`lm:Z-grid`). -/
theorem green_centered_grid_error_eq (z : PositiveGreenFunction)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) (a : ℝ) :
    greenGridLogError z p - (a + 1 / 24) * (p.1.2.2.1 - p.1.1) =
      Real.log (GreensCDRP.normalizedGreen z.1 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) +
      Real.log (GreensCDRP.heat (p.1.2.2.1 - p.1.1) 0) - a * (p.1.2.2.1 - p.1.1) := by
  have hd : 0 < p.1.2.2.1 - p.1.1 := sub_pos.mpr p.2
  have hp : 0 < GreensCDRP.normalizedGreen z.1 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le := z.2 ⟨(p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2), by change p.1.1 ≤ p.1.2.2.1; exact p.2.le⟩
  have hh := GreensCDRP.HeatKernel.heat_pos hd (p.1.2.2.2 - p.1.2.1)
  have hs : 0 < Real.sqrt (2 * Real.pi * (p.1.2.2.1 - p.1.1)) := Real.sqrt_pos.2 (by positivity)
  -- Separate the displacement from the diagonal heat normalization.
  have hlog : Real.log (GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1)) =
      -Real.log (Real.sqrt (2 * Real.pi * (p.1.2.2.1 - p.1.1))) -
        (p.1.2.2.2 - p.1.2.1) ^ 2 / (2 * (p.1.2.2.1 - p.1.1)) := by
    rw [GreensCDRP.heat]
    simp only [Set.indicator_of_mem (show p.1.2.2.1 - p.1.1 ∈ Set.Ioi (0 : ℝ) from hd),
      mul_one, Real.log_mul (inv_ne_zero hs.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
    ring
  change Real.log (GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) *
    GreensCDRP.normalizedGreen z.1 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) + _ + _ - _ = _
  rw [Real.log_mul hh.ne' hp.ne', hlog, GreensCDRP.log_heat_zero hd,
    Real.log_sqrt (by positivity : 0 ≤ 2 * Real.pi * (p.1.2.2.1 - p.1.1)),
    Real.log_mul (by positivity : 2 * Real.pi ≠ 0) hd.ne']
  ring

/-- The diagonal heat logarithm is uniformly sublinear for durations between
one and the box size, using `GreensCDRP.log_heat_zero` (`lm:Z-grid`). -/
theorem green_diagonal_heat_log_sublinear (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ d : ℝ, 1 ≤ d → d ≤ (N : ℝ) →
      |Real.log (GreensCDRP.heat d 0)| ≤ ε * N := by
  -- The logarithm of the box size grows sublinearly.
  have hn : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hn
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using h
  have hc : Filter.Tendsto (fun N : ℕ => |Real.log (2 * Real.pi)| / (N : ℝ))
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hn
  have ht : Filter.Tendsto (fun N : ℕ =>
      (|Real.log (2 * Real.pi)| + Real.log (N : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [← add_div, add_zero] using hc.add hlog
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (ht.eventually_lt_const hε)
  refine ⟨max 1 N₀, ?_⟩
  intro N hN d hd hdN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 1) ((le_max_left 1 N₀).trans hN))
  have hdp : 0 < d := zero_lt_one.trans_le hd
  have hdl : 0 ≤ Real.log d := Real.log_nonneg hd
  have hlogle : Real.log d ≤ Real.log (N : ℝ) := Real.log_le_log hdp hdN
  have hsmall : |Real.log (2 * Real.pi)| + Real.log (N : ℝ) ≤ ε * N :=
    (div_le_iff₀ hNp).1 (hN₀ N ((le_max_right 1 N₀).trans hN)).le
  -- Expand the heat logarithm and dominate both logarithmic terms.
  rw [GreensCDRP.log_heat_zero hdp]
  have habs := abs_add_le (Real.log (2 * Real.pi)) (Real.log d)
  rw [abs_of_nonneg hdl] at habs
  have hbound : 0 ≤ |Real.log (2 * Real.pi)| + Real.log (N : ℝ) := by
    exact add_nonneg (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast ((le_max_left 1 N₀).trans hN)))
  rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [habs, hlogle, hsmall, hbound]

/-- The centered terminal-grid limit implies the integer-time expanding-box
estimate used by `green_rate_heat_integral_tendsto` (`lm:Z-grid`). -/
theorem green_rate_integer_box_of_grid (z : PositiveGreenFunction) (a : ℝ)
    (hgrid : Tendsto (greenTerminalCenteredGridError z a greenUpperTimeMesh
      greenUpperTimeMesh greenUpperSpaceMesh 1 1 (1 / 4)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (n : ℕ) (y : ℝ), (n : ℝ) + 1 ≤ (N : ℝ) → |y| ≤ (N : ℝ) →
        |Real.log (GreensCDRP.normalizedGreen z.1 1 0 y ((n : ℝ) + 1) 0
          (by positivity)) - a * ((n : ℝ) + 1)| ≤ ε * N := by
  intro ε hε
  -- Split the margin between the grid error and diagonal heat correction.
  have he : 0 < ε / 2 := by positivity
  have hg := (ENNReal.tendsto_nhds_zero.1 hgrid) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.mpr he)
  obtain ⟨Ng, hNg⟩ := eventually_atTop.1 hg
  obtain ⟨Nh, hNh⟩ := green_diagonal_heat_log_sublinear (ε / 2) he
  refine ⟨max (Ng : ℕ) (max Nh 1), ?_⟩
  intro N hN n y hd hy
  have hNpos : 0 < N := by have := (le_max_right (Ng : ℕ) (max Nh 1)).trans hN; omega
  let k : ℕ+ := ⟨N, hNpos⟩
  have hkg : Ng ≤ k := by
    change (Ng : ℕ) ≤ N
    exact (le_max_left _ _).trans hN
  let p : ↥GreensCDRP.strictTimeOrderedQuadruples :=
    ⟨(0, y, (n : ℝ) + 1, 0), by change (0 : ℝ) < (n : ℝ) + 1; positivity⟩
  have hp : p ∈ greenTerminalGridBox greenUpperTimeMesh greenUpperTimeMesh
      greenUpperSpaceMesh 1 1 (1 / 4) k :=
    green_rate_terminal_grid_mem k n y hd hy
  have hpoint := green_terminal_centered_grid_error_pointwise z a greenUpperTimeMesh
    greenUpperTimeMesh greenUpperSpaceMesh 1 1 (1 / 4) k (ε / 2) he.le
      (hNg k hkg) ⟨p, hp⟩
  rw [green_centered_grid_error_eq] at hpoint
  have hh := hNh N ((le_max_left Nh 1).trans ((le_max_right _ _).trans hN))
    ((n : ℝ) + 1) (by have := Nat.cast_nonneg (α := ℝ) n; linarith) hd
  -- Remove the diagonal logarithm by the triangle inequality.
  have htri := abs_sub
    (Real.log (GreensCDRP.normalizedGreen z.1 1 0 y ((n : ℝ) + 1) 0 (by positivity)) +
      Real.log (GreensCDRP.heat ((n : ℝ) + 1) 0) - a * ((n : ℝ) + 1))
    (Real.log (GreensCDRP.heat ((n : ℝ) + 1) 0))
  dsimp only [p, k] at hpoint
  simp only [sub_zero] at hpoint
  have heq : Real.log (GreensCDRP.normalizedGreen z.1 1 0 y ((n : ℝ) + 1) 0
      (by positivity)) - a * ((n : ℝ) + 1) =
      (Real.log (GreensCDRP.normalizedGreen z.1 1 0 y ((n : ℝ) + 1) 0 (by positivity)) +
        Real.log (GreensCDRP.heat ((n : ℝ) + 1) 0) - a * ((n : ℝ) + 1)) -
        Real.log (GreensCDRP.heat ((n : ℝ) + 1) 0) := by ring
  rw [heq]
  have hpoint' : |Real.log (GreensCDRP.normalizedGreen z.1 1 0 y ((n : ℝ) + 1) 0
      (by positivity)) + Real.log (GreensCDRP.heat ((n : ℝ) + 1) 0) -
      a * ((n : ℝ) + 1)| ≤ ε / 2 * N := hpoint
  linarith only [htri, hpoint', hh]

/-- Standard two-sided Brownian paths have the affine envelopes required by
`green_rate_heat_integral_tendsto`, by `brownian_two_sided_ae_linear_growth_provider`. -/
theorem green_rate_brownian_envelope (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∀ᵐ B ∂BM, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : ℝ, |B x| ≤ K + ε * |x| := by
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider
    BM (fun B => B)).mpr hBM
  -- The accepted two-sided maximal-tail result supplies a simultaneous envelope.
  filter_upwards [PathLaws.brownian_two_sided_ae_linear_growth_provider BM
    (fun _ : Unit => fun B => B) (fun _ => hb.1) (fun _ => hb.2.1)] with B hB
  intro ε hε
  obtain ⟨K, _, hK⟩ := (hB ε hε).2
  exact ⟨K, fun x => hK () x⟩

/-- The actual Brownian-start height has the centered grid rate, by
`green_rate_heat_integral_tendsto` and `brownianStartValue_solution` (`f-la`). -/
theorem green_rate_brownian_start_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (a : ℝ)
    (hgrid : ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
      Tendsto (greenTerminalCenteredGridError ⟨Z ω, hz⟩ a greenUpperTimeMesh
        greenUpperTimeMesh greenUpperSpaceMesh 1 1 (1 / 4)) atTop (𝓝 0)) :
    ∀ᵐ p ∂P.prod BM, Tendsto (fun n : ℕ =>
      Real.log (brownianStartValue 0 (U p) (n + 1) (by positivity) 0) / (n + 1 : ℝ))
      atTop (𝓝 a) := by
  -- Transfer both independent almost-sure events to the product space.
  filter_upwards [hU, (Measure.quasiMeasurePreserving_fst (μ := P) (ν := BM)).ae hgrid,
    (Measure.quasiMeasurePreserving_snd (μ := P) (ν := BM)).ae
      (green_rate_brownian_envelope BM hBM)] with p hp hg hb
  obtain ⟨hz, hg⟩ := hg
  let z : PositiveGreenFunction := ⟨Z p.1, hz⟩
  let R (n : ℕ) (x : ℝ) := GreensCDRP.normalizedGreen z.1 1 0 x ((n : ℝ) + 1) 0 (by positivity)
  have hR (n : ℕ) : Measurable (R n) := by
    apply Continuous.measurable
    change Continuous (fun x : ℝ => z.1 (⟨(0, x, (n : ℝ) + 1, 0), by change (0 : ℝ) ≤ (n : ℝ) + 1; positivity⟩, 1))
    exact z.1.continuous.comp (by fun_prop)
  have hpos (n : ℕ) (x : ℝ) : 0 < R n x := by
    exact z.2 ⟨(0, x, (n : ℝ) + 1, 0), by change (0 : ℝ) ≤ (n : ℝ) + 1; positivity⟩
  -- Apply the full-line estimate to the actual normalized Green slice.
  have hshape := green_rate_integer_box_of_grid z a hg
  have hlim := (green_rate_heat_integral_tendsto R hR hpos p.2 a hshape hb).2
  apply hlim.congr'
  filter_upwards [] with n
  have hval := brownianStartValue_solution (Z p.1) p.2 0 0 (U p) hp
    ((n : ℝ) + 1) (by positivity) 0
  have heq := hval.2.2.2.2.2.2
  simp only [GreensCDRP.greenFunction, sub_zero, brownianTiltFamily,
    KPZInvariance.initialProfile, zero_mul, add_zero] at heq
  congr 1
  congr 1
  simpa only [R, z, mul_assoc, ContinuousMap.coe_mk] using heq.symm

/-- The normalized Green mean rate is minus one twenty-fourth, conditional on
one numerical reference-cell tail at `C = 1`; `lm:Z-grid`, `f-la`, `SHE`. -/
theorem normalized_green_rate_eq_neg_one_div_twenty_four_of_reference_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (htail : ∀ η : ℝ, 0 < η → ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (n : ℕ+), n₀ ≤ (n : ℕ) →
        ∀ d : Set.Ioi (0 : ℝ), 1 ≤ (d : ℝ) →
        (d : ℝ) ≤ 2 * ((1 : ℝ) + 2) * (n : ℝ) →
        P {ω | ∃ hz : green_positive (Z ω), η * (n : ℝ) <
          greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
            ENNReal.ofReal (A * Real.exp (-b * (n : ℝ)))) :
    ∃ m : Set.Ioi (0 : ℝ) → ℝ,
      (∀ d, GreensCDRP.normalized_green_mean_value P Z d (m d)) ∧
      IsLUB (Set.range (fun d : Set.Ioi (0 : ℝ) => m d / d.1)) (-(1 : ℝ) / 24) ∧
      Tendsto (fun d : Set.Ioi (0 : ℝ) => m d / d.1)
        (Filter.comap Subtype.val atTop) (𝓝 (-(1 : ℝ) / 24)) := by
  -- The accepted grid theorem gives a common mean and its unknown rate.
  obtain ⟨m, hm, a, hlub, hlim, hgrid⟩ := green_unknown_centered_grid_control
    P W hW Z hZ greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh
      1 (1 / 4) (by norm_num) (by norm_num) (green_upper_mesh_polynomial_count 1 (1 / 4)) htail
  have hgrid' : ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
      Tendsto (greenTerminalCenteredGridError ⟨Z ω, hz⟩ a greenUpperTimeMesh
        greenUpperTimeMesh greenUpperSpaceMesh 1 1 (1 / 4)) atTop (𝓝 0) := by
    filter_upwards [hgrid] with ω hω
    obtain ⟨hz, hω⟩ := hω
    exact ⟨hz, (hω 1 (by norm_num)).2⟩
  -- Choose the independent Brownian law and its single measurable solution.
  obtain ⟨BM, ⟨hBMprob, hBM⟩, _⟩ :=
    PathLaws.existsUnique_two_sided_brownian_with_drift_law_provider 1 0 (by norm_num)
  let : IsProbabilityMeasure BM := hBMprob
  obtain ⟨U, hUm, hU, hmean⟩ := stationary_brownian_mean_provider P W hW Z hZ BM hBM
  have hpath := green_rate_brownian_start_tendsto P Z BM hBM U hU a hgrid'
  have hE := (stationary_brownian_start_normalized_height_expectation_transfer
    P W hW Z hZ BM hBM U hUm hU a hpath).2.2
  -- The stationary mean gives the same expectation at every integer time.
  have hconst : (fun n : ℕ => ∫ p, Real.log (brownianStartValue 0 (U p)
      (n + 1) (by positivity) 0) / (n + 1 : ℝ) ∂P.prod BM) = fun _ => (-(1 : ℝ) / 24) := by
    funext n
    rw [integral_div]
    have hm' := (hmean ⟨(n : ℝ) + 1, by change (0 : ℝ) ≤ (n : ℝ) + 1; positivity⟩).2
    rw [hm']
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hconst] at hE
  have ha : a = -(1 : ℝ) / 24 := (tendsto_nhds_unique hE tendsto_const_nhds)
  exact ⟨m, hm, ha ▸ hlub, ha ▸ hlim⟩

end KPZErgodicity

end
