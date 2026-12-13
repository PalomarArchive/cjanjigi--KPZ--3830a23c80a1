module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.MildSolutions.GreenComposition
import GreensCDRP.Continuity.RnPolynomialBounds
import GaussianAnalysis.HeatKernel.PolynomialGaussianWeight
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Simultaneous Green-kernel composition (`lem:ChaKol`). -/

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal
universe u

open Filter Topology in
/-- The fixed-parameter identity of `lem:ChaKol` for one realization of the field, at
`(s, y, β, r)`, for all later `t` and all `x`. -/
private def ChaKolAt (zf : C(↥timeOrderedQuadruples × ℝ, ℝ)) (s y β r : ℝ) (hsr : s < r) : Prop :=
  ∀ (t x : ℝ) (hrt : r < t),
    Integrable (fun z =>
      (heat (t - r) (x - z) * zf (⟨(r, z, t, x), hrt.le⟩, β)) *
      (heat (r - s) (z - y) * zf (⟨(s, y, r, z), hsr.le⟩, β))) ∧
    heat (t - s) (x - y) * zf (⟨(s, y, t, x), (hsr.trans hrt).le⟩, β) =
      ∫ z : ℝ,
        (heat (t - r) (x - z) * zf (⟨(r, z, t, x), hrt.le⟩, β)) *
        (heat (r - s) (z - y) * zf (⟨(s, y, r, z), hsr.le⟩, β))

open Filter Topology in
private theorem continuous_field_ck (zf : C(↥timeOrderedQuadruples × ℝ, ℝ)) {α : Type*}
    [TopologicalSpace α] (g : α → ℝ × ℝ × ℝ × ℝ) (hg : Continuous g)
    (hmem : ∀ a, g a ∈ timeOrderedQuadruples) (γ : α → ℝ) (hγ : Continuous γ) :
    Continuous (fun a => zf (⟨g a, hmem a⟩, γ a)) :=
  zf.continuous.comp ((hg.subtype_mk hmem).prodMk hγ)

open Filter Topology in
/-- The heat kernel is continuous at every point of positive time. -/
private theorem continuousAt_heat_ck {τ₀ ξ₀ : ℝ} (h : 0 < τ₀) :
    ContinuousAt (fun q : ℝ × ℝ => heat q.1 q.2) (τ₀, ξ₀) := by
  have heq : (fun q : ℝ × ℝ => (Real.sqrt (2 * Real.pi * q.1))⁻¹ *
      Real.exp (-(q.2 ^ 2) / (2 * q.1))) =ᶠ[𝓝 (τ₀, ξ₀)] fun q : ℝ × ℝ => heat q.1 q.2 := by
    filter_upwards [(continuous_fst.tendsto (τ₀, ξ₀)).eventually (lt_mem_nhds h)] with q hq
    simp only [heat, Set.indicator_of_mem (Set.mem_Ioi.2 hq), mul_one]
  refine ContinuousAt.congr ?_ heq
  have h2 : 2 * τ₀ ≠ 0 := by positivity
  have hs : Real.sqrt (2 * Real.pi * τ₀) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  exact ((Real.continuous_sqrt.continuousAt.comp (x := (τ₀, ξ₀))
      (f := fun q : ℝ × ℝ => 2 * Real.pi * q.1) (by fun_prop)).inv₀ hs).mul
    (Real.continuous_exp.continuousAt.comp
      ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ => -(q.2 ^ 2)) (τ₀, ξ₀)).div
        (by fun_prop) h2))

open Filter Topology in
/-- A Gaussian bound for the heat kernel, uniform over durations in `[δ, 2T]`. -/
private theorem heat_le_gauss_ck {τ δ T ξ : ℝ} (hδ : 0 < δ) (hδτ : δ ≤ τ) (hτT : τ ≤ 2 * T) :
    heat τ ξ ≤ (Real.sqrt (2 * Real.pi * δ))⁻¹ * Real.exp (-(ξ ^ 2) / (4 * T)) := by
  have hτ : 0 < τ := hδ.trans_le hδτ
  delta heat
  rw [Set.indicator_of_mem (Set.mem_Ioi.2 hτ), mul_one]
  refine mul_le_mul (inv_anti₀ (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))) (Real.exp_le_exp.2 ?_)
    (Real.exp_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg _))
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg ξ) (by positivity) (by linarith)

open Filter Topology in
/-- `exp(-(a - b)²/(4T)) ≤ exp(a²/(4T)) exp(-b²/(8T))`, from `(a - b)² ≥ b²/2 - a²`. -/
private theorem exp_shift_le_ck {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    Real.exp (-((a - b) ^ 2) / (4 * T)) ≤
      Real.exp (a ^ 2 / (4 * T)) * Real.exp (-(1 / (8 * T) * b ^ 2)) := by
  have hT0 : T ≠ 0 := hT.ne'
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have e1 : -((a - b) ^ 2) / (4 * T) = -(2 * (a - b) ^ 2) / (8 * T) := by
    field_simp
    ring
  have e2 : a ^ 2 / (4 * T) + -(1 / (8 * T) * b ^ 2) = (2 * a ^ 2 - b ^ 2) / (8 * T) := by
    field_simp
    ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (2 * a - b)]) (by positivity)

open Filter Topology in
/-- `1 + |a|⁴ + |b|⁴ ≤ (1 + K⁴)(1 + |b|⁴)` when `|a| ≤ K`. -/
private theorem poly_le_ck {a b K : ℝ} (ha : |a| ≤ K) :
    1 + |a| ^ (4 : ℝ) + |b| ^ (4 : ℝ) ≤ (1 + K ^ (4 : ℝ)) * (1 + |b| ^ (4 : ℝ)) := by
  have h1 : |a| ^ (4 : ℝ) ≤ K ^ (4 : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg a) ha (by norm_num)
  have h2 : 0 ≤ |b| ^ (4 : ℝ) := Real.rpow_nonneg (abs_nonneg b) _
  have h3 : 0 ≤ K ^ (4 : ℝ) := h1.trans' (Real.rpow_nonneg (abs_nonneg a) _)
  nlinarith [mul_nonneg h3 h2]

open Filter Topology in
/-- `(1 + |z|⁴)² exp(-c z²)` is integrable. -/
private theorem integrable_poly_sq_gauss_ck {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℝ =>
      (1 + |z| ^ (4 : ℝ)) * ((1 + |z| ^ (4 : ℝ)) * Real.exp (-(c * z ^ 2)))) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hc4 : 0 < c / 2 / 2 := half_pos hc2
  have hcont : Continuous (fun z : ℝ =>
      (1 + |z| ^ (4 : ℝ)) * ((1 + |z| ^ (4 : ℝ)) * Real.exp (-(c * z ^ 2)))) := by
    have hp : Continuous (fun z : ℝ => |z| ^ (4 : ℝ)) :=
      continuous_abs.rpow_const fun _ => Or.inr (by norm_num)
    fun_prop
  refine ((integrable_exp_neg_mul_sq hc4).const_mul
    ((1 + 8 / c ^ 2) * (1 + 8 / (c / 2) ^ 2))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have hp0 : 0 ≤ 1 + |z| ^ (4 : ℝ) := by positivity
  have h1 := GaussianAnalysis.one_add_rpow_four_mul_exp_le hc z
  have h2 := GaussianAnalysis.one_add_rpow_four_mul_exp_le hc2 z
  have hA : 0 ≤ 1 + 8 / c ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  calc (1 + |z| ^ (4 : ℝ)) * ((1 + |z| ^ (4 : ℝ)) * Real.exp (-(c * z ^ 2)))
      ≤ (1 + |z| ^ (4 : ℝ)) * ((1 + 8 / c ^ 2) * Real.exp (-(c / 2 * z ^ 2))) :=
        mul_le_mul_of_nonneg_left h1 hp0
    _ = (1 + 8 / c ^ 2) * ((1 + |z| ^ (4 : ℝ)) * Real.exp (-(c / 2 * z ^ 2))) := by ring
    _ ≤ (1 + 8 / c ^ 2) * ((1 + 8 / (c / 2) ^ 2) * Real.exp (-(c / 2 / 2 * z ^ 2))) :=
        mul_le_mul_of_nonneg_left h2 hA
    _ = (1 + 8 / c ^ 2) * (1 + 8 / (c / 2) ^ 2) * Real.exp (-(c / 2 / 2) * z ^ 2) := by
        rw [neg_mul]
        ring

open Filter Topology in
/-- `lem:ChaKol`: the Green kernels compose, with integrability, simultaneously at all parameters. -/
theorem isRnField_integral_green_mul_green :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ (s y t x β r : ℝ) (hsr : s < r) (hrt : r < t),
        Integrable (fun z =>
          (heat (t - r) (x - z) * Z ω (⟨(r, z, t, x), hrt.le⟩, β)) *
          (heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hsr.le⟩, β))) ∧
        heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), (hsr.trans hrt).le⟩, β) =
          ∫ z : ℝ,
            (heat (t - r) (x - z) * Z ω (⟨(r, z, t, x), hrt.le⟩, β)) *
            (heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hsr.le⟩, β)) :=
  by
  intro Ω _ P _ W hW Z hZ
  -- One event for countably many rational parameters `(s, y, r, β)` with `β ≠ 0` (H24).
  have hQ : ∀ᵐ ω ∂P, ∀ q : ℚ × ℚ × ℚ × ℚ, ∀ (hsr : (q.1 : ℝ) < q.2.2.1),
      (q.2.2.2 : ℝ) ≠ 0 → ChaKolAt (Z ω) q.1 q.2.1 q.2.2.2 q.2.2.1 hsr := by
    rw [ae_all_iff]
    intro q
    by_cases hsr : (q.1 : ℝ) < q.2.2.1
    · by_cases hβ : (q.2.2.2 : ℝ) = 0
      · exact Eventually.of_forall fun ω _ h => absurd hβ h
      · filter_upwards [isRnField_integral_green_mul_green_fixed Ω P W hW Z hZ q.1 q.2.1
          q.2.2.2 q.2.2.1 hsr hβ] with ω hω _ _
        exact hω
    · exact Eventually.of_forall fun ω h => absurd h hsr
  -- The event of the polynomial bounds (`cor:growth`, HG).
  filter_upwards [hQ, isRnField_poly_bounds_ae Ω P W hW Z hZ] with ω hQω hpω
  intro s y t x β r hsr hrt
  have hZeq : ∀ (a b : ℝ × ℝ × ℝ × ℝ) (ha : a ∈ timeOrderedQuadruples) (hb : b ∈ timeOrderedQuadruples) (γ : ℝ),
      a = b → Z ω (⟨a, ha⟩, γ) = Z ω (⟨b, hb⟩, γ) := by
    rintro a b ha hb γ rfl
    rfl
  -- Both sides as functions of `p = (s', y', r', β')`, extended continuously by clamping.
  let G : ℝ × ℝ × ℝ × ℝ → ℝ → ℝ := fun p z =>
    (heat (t - p.2.2.1) (x - z) *
      Z ω (⟨(min p.2.2.1 t, z, t, x), min_le_right p.2.2.1 t⟩, p.2.2.2)) *
    (heat (p.2.2.1 - p.1) (z - p.2.1) *
      Z ω (⟨(min p.1 p.2.2.1, p.2.1, p.2.2.1, z), min_le_right p.1 p.2.2.1⟩, p.2.2.2))
  let L : ℝ × ℝ × ℝ × ℝ → ℝ := fun p =>
    heat (t - p.1) (x - p.2.1) *
      Z ω (⟨(min p.1 t, p.2.1, t, x), min_le_right p.1 t⟩, p.2.2.2)
  have hG : ∀ (p : ℝ × ℝ × ℝ × ℝ) (h1 : p.1 < p.2.2.1) (h2 : p.2.2.1 < t) (z : ℝ),
      G p z = (heat (t - p.2.2.1) (x - z) * Z ω (⟨(p.2.2.1, z, t, x), h2.le⟩, p.2.2.2)) *
        (heat (p.2.2.1 - p.1) (z - p.2.1) * Z ω (⟨(p.1, p.2.1, p.2.2.1, z), h1.le⟩, p.2.2.2)) := by
    intro p h1 h2 z
    have e1 : Z ω (⟨(min p.2.2.1 t, z, t, x), min_le_right p.2.2.1 t⟩, p.2.2.2) =
        Z ω (⟨(p.2.2.1, z, t, x), h2.le⟩, p.2.2.2) :=
      hZeq _ _ _ _ _ (by rw [min_eq_left h2.le])
    have e2 : Z ω (⟨(min p.1 p.2.2.1, p.2.1, p.2.2.1, z), min_le_right p.1 p.2.2.1⟩, p.2.2.2) =
        Z ω (⟨(p.1, p.2.1, p.2.2.1, z), h1.le⟩, p.2.2.2) :=
      hZeq _ _ _ _ _ (by rw [min_eq_left h1.le])
    exact congrArg₂ (· * ·) (congrArg (fun w => heat (t - p.2.2.1) (x - z) * w) e1)
      (congrArg (fun w => heat (p.2.2.1 - p.1) (z - p.2.1) * w) e2)
  have hL : ∀ (p : ℝ × ℝ × ℝ × ℝ) (h1 : p.1 < t),
      L p = heat (t - p.1) (x - p.2.1) * Z ω (⟨(p.1, p.2.1, t, x), h1.le⟩, p.2.2.2) := by
    intro p h1
    have e : Z ω (⟨(min p.1 t, p.2.1, t, x), min_le_right p.1 t⟩, p.2.2.2) =
        Z ω (⟨(p.1, p.2.1, t, x), h1.le⟩, p.2.2.2) :=
      hZeq _ _ _ _ _ (by rw [min_eq_left h1.le])
    exact congrArg (fun w => heat (t - p.1) (x - p.2.1) * w) e
  have hGc : ∀ p : ℝ × ℝ × ℝ × ℝ, Continuous (G p) := fun p =>
    (((HeatKernel.continuous_heat_space _).comp (continuous_const.sub continuous_id)).mul
      (continuous_field_ck (Z ω) (fun z : ℝ => (min p.2.2.1 t, z, t, x)) (by fun_prop)
        (fun _ => min_le_right p.2.2.1 t) (fun _ => p.2.2.2) continuous_const)).mul
    (((HeatKernel.continuous_heat_space _).comp (continuous_id.sub continuous_const)).mul
      (continuous_field_ck (Z ω) (fun z : ℝ => (min p.1 p.2.2.1, p.2.1, p.2.2.1, z))
        (by fun_prop) (fun _ => min_le_right p.1 p.2.2.1) (fun _ => p.2.2.2) continuous_const))
  -- The rational parameters with `β' ≠ 0` and `s' < r' < t` accumulate at `(s, y, r, β)`.
  let castMap : ℚ × ℚ × ℚ × ℚ → ℝ × ℝ × ℝ × ℝ :=
    Prod.map ((↑) : ℚ → ℝ) (Prod.map ((↑) : ℚ → ℝ) (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)))
  let S : Set (ℝ × ℝ × ℝ × ℝ) := ({p | p.1 < p.2.2.1} ∩ {p | p.2.2.1 < t}) ∩
    (Set.range castMap ∩ {p | p.2.2.2 ≠ 0})
  have hS : ∀ p ∈ S, L p = ∫ z, G p z := by
    rintro p ⟨⟨h1, h2⟩, ⟨q, rfl⟩, hβ⟩
    calc L (castMap q) = _ := hL (castMap q) (h1.trans h2)
      _ = _ := (hQω q h1 hβ t x h2).2
      _ = ∫ z, G (castMap q) z :=
        integral_congr_ae (Eventually.of_forall fun z => (hG _ h1 h2 z).symm)
  have hdense : Dense (Set.range castMap ∩ {p : ℝ × ℝ × ℝ × ℝ | p.2.2.2 ≠ 0}) := by
    refine Dense.inter_of_isOpen_right (Rat.denseRange_cast.prodMap
      (Rat.denseRange_cast.prodMap (Rat.denseRange_cast.prodMap Rat.denseRange_cast))) ?_
      (isOpen_ne_fun (by fun_prop) continuous_const)
    have he : {p : ℝ × ℝ × ℝ × ℝ | p.2.2.2 ≠ 0} =
        Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ ({0}ᶜ : Set ℝ))) := by
      ext p
      simp
    rw [he]
    exact dense_univ.prod (dense_univ.prod (dense_univ.prod (dense_compl_singleton 0)))
  have hU : IsOpen ({p : ℝ × ℝ × ℝ × ℝ | p.1 < p.2.2.1} ∩ {p | p.2.2.1 < t}) :=
    (isOpen_lt (f := fun p : ℝ × ℝ × ℝ × ℝ => p.1) (g := fun p => p.2.2.1)
      (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1) (g := fun _ => t)
      (by fun_prop) continuous_const)
  have hcl : ((s, y, r, β) : ℝ × ℝ × ℝ × ℝ) ∈ closure S :=
    hdense.open_subset_closure_inter hU ⟨hsr, hrt⟩
  -- Continuity of the left side.
  have hLc : ContinuousAt L (s, y, r, β) := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => heat (t - p.1) (x - p.2.1)) (s, y, r, β) :=
      (continuousAt_heat_ck (ξ₀ := x - y) (sub_pos.2 (hsr.trans hrt))).comp
        (x := ((s, y, r, β) : ℝ × ℝ × ℝ × ℝ))
        (f := fun p : ℝ × ℝ × ℝ × ℝ => (t - p.1, x - p.2.1)) (by fun_prop)
    have h2 := continuous_field_ck (Z ω) (fun p : ℝ × ℝ × ℝ × ℝ => (min p.1 t, p.2.1, t, x))
      (by fun_prop) (fun p => min_le_right p.1 t) (fun p => p.2.2.2) (by fun_prop)
    exact h1.mul h2.continuousAt
  -- Constants of the domination near `(s, y, r, β)`.
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (min ((r - s) / 4) ((t - r) / 4)) 1 := ⟨_, rfl⟩
  have hη1 : η ≤ (r - s) / 4 := by
    rw [hηdef]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ (t - r) / 4 := by
    rw [hηdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ 1 := by
    rw [hηdef]
    exact min_le_right _ _
  have hη : 0 < η := by
    rw [hηdef]
    exact lt_min (lt_min (by linarith) (by linarith)) one_pos
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = |s| + |r| + |t| + 1 := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = |β| + 1 := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = |x| + |y| + 1 := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min ((r - s) / 2) ((t - r) / 2) := ⟨_, rfl⟩
  have hδ1 : δ ≤ (r - s) / 2 := by
    rw [hδdef]
    exact min_le_left _ _
  have hδ2 : δ ≤ (t - r) / 2 := by
    rw [hδdef]
    exact min_le_right _ _
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (by linarith) (by linarith)
  have hT : 0 < T := by
    rw [hTdef]
    positivity
  have hB : 0 < B := by
    rw [hBdef]
    positivity
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    positivity
  obtain ⟨C, hC, hCb⟩ := hpω T B hT hB
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (Real.sqrt (2 * Real.pi * δ))⁻¹ := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := by
    rw [hc₀]
    positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (c₀ * Real.exp (x ^ 2 / (4 * T)) * (C * (1 + K ^ (4 : ℝ)))) *
      (c₀ * Real.exp (K ^ 2 / (4 * T)) * (C * (1 + K ^ (4 : ℝ)))) := ⟨_, rfl⟩
  let bound : ℝ → ℝ := fun z => M * ((1 + |z| ^ (4 : ℝ)) *
    ((1 + |z| ^ (4 : ℝ)) * Real.exp (-(1 / (4 * T) * z ^ 2))))
  have hbound_int : Integrable bound :=
    (integrable_poly_sq_gauss_ck (by positivity : (0 : ℝ) < 1 / (4 * T))).const_mul M
  have hZpos : ∀ (a b c d γ : ℝ) (h : a ≤ c), a ∈ Set.Icc (-T) T → c ∈ Set.Icc (-T) T →
      γ ∈ Set.Icc (-B) B → 0 ≤ Z ω (⟨(a, b, c, d), h⟩, γ) := by
    intro a b c d γ h ha hc hγ
    refine le_trans ?_ (hCb a b c d γ h ha hc hγ).1
    positivity
  have hev : ∀ᶠ p in 𝓝 ((s, y, r, β) : ℝ × ℝ × ℝ × ℝ),
      |p.1 - s| < η ∧ |p.2.1 - y| < η ∧ |p.2.2.1 - r| < η ∧ |p.2.2.2 - β| < η := by
    have e1 := (continuous_fst.tendsto ((s, y, r, β) : ℝ × ℝ × ℝ × ℝ)).eventually
      (Metric.ball_mem_nhds s hη)
    have e2 := ((continuous_fst.comp continuous_snd).tendsto
      ((s, y, r, β) : ℝ × ℝ × ℝ × ℝ)).eventually (Metric.ball_mem_nhds y hη)
    have e3 := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto
      ((s, y, r, β) : ℝ × ℝ × ℝ × ℝ)).eventually (Metric.ball_mem_nhds r hη)
    have e4 := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto
      ((s, y, r, β) : ℝ × ℝ × ℝ × ℝ)).eventually (Metric.ball_mem_nhds β hη)
    filter_upwards [e1, e2, e3, e4] with p h1 h2 h3 h4
    simp only [Real.dist_eq] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  -- Domination from the polynomial bounds of the field and Gaussian bounds of the kernels.
  have hbd : ∀ᶠ p in 𝓝 ((s, y, r, β) : ℝ × ℝ × ℝ × ℝ), ∀ᵐ z ∂(volume : Measure ℝ),
      ‖G p z‖ ≤ bound z := by
    filter_upwards [hev] with p hp
    refine Eventually.of_forall fun z => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hp
    obtain ⟨h1l, h1u⟩ := abs_lt.1 h1
    obtain ⟨h2l, h2u⟩ := abs_lt.1 h2
    obtain ⟨h3l, h3u⟩ := abs_lt.1 h3
    obtain ⟨h4l, h4u⟩ := abs_lt.1 h4
    have hsI : p.1 ∈ Set.Icc (-T) T :=
      ⟨by linarith [neg_abs_le s, abs_nonneg r, abs_nonneg t],
        by linarith [le_abs_self s, abs_nonneg r, abs_nonneg t]⟩
    have hrI : p.2.2.1 ∈ Set.Icc (-T) T :=
      ⟨by linarith [neg_abs_le r, abs_nonneg s, abs_nonneg t],
        by linarith [le_abs_self r, abs_nonneg s, abs_nonneg t]⟩
    have htI : t ∈ Set.Icc (-T) T :=
      ⟨by linarith [neg_abs_le t, abs_nonneg s, abs_nonneg r],
        by linarith [le_abs_self t, abs_nonneg s, abs_nonneg r]⟩
    have hβI : p.2.2.2 ∈ Set.Icc (-B) B :=
      ⟨by linarith [neg_abs_le β], by linarith [le_abs_self β]⟩
    have hmin1 : min p.2.2.1 t ∈ Set.Icc (-T) T :=
      ⟨le_min hrI.1 htI.1, (min_le_left _ _).trans hrI.2⟩
    have hmin2 : min p.1 p.2.2.1 ∈ Set.Icc (-T) T :=
      ⟨le_min hsI.1 hrI.1, (min_le_left _ _).trans hsI.2⟩
    have hd1 : δ ≤ t - p.2.2.1 := by linarith
    have hd1' : t - p.2.2.1 ≤ 2 * T := by linarith [htI.2, hrI.1]
    have hd2 : δ ≤ p.2.2.1 - p.1 := by linarith
    have hd2' : p.2.2.1 - p.1 ≤ 2 * T := by linarith [hrI.2, hsI.1]
    have hyK : |p.2.1| ≤ K := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le y, abs_nonneg x]
      · linarith [le_abs_self y, abs_nonneg x]
    have hxK : |x| ≤ K := by linarith [abs_nonneg y]
    have hZ1 := hCb (min p.2.2.1 t) z t x p.2.2.2 (min_le_right p.2.2.1 t) hmin1 htI hβI
    have hZ2 := hCb (min p.1 p.2.2.1) p.2.1 p.2.2.1 z p.2.2.2 (min_le_right p.1 p.2.2.1)
      hmin2 hrI hβI
    have hZ1' : Z ω (⟨(min p.2.2.1 t, z, t, x), min_le_right p.2.2.1 t⟩, p.2.2.2) ≤
        C * (1 + K ^ (4 : ℝ)) * (1 + |z| ^ (4 : ℝ)) := by
      calc _ ≤ C * (1 + |x| ^ (4 : ℝ) + |z| ^ (4 : ℝ)) := hZ1.2
        _ ≤ C * ((1 + K ^ (4 : ℝ)) * (1 + |z| ^ (4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (poly_le_ck hxK) hC.le
        _ = _ := by ring
    have hZ2' : Z ω (⟨(min p.1 p.2.2.1, p.2.1, p.2.2.1, z), min_le_right p.1 p.2.2.1⟩,
        p.2.2.2) ≤
        C * (1 + K ^ (4 : ℝ)) * (1 + |z| ^ (4 : ℝ)) := by
      have h' : 1 + |z| ^ (4 : ℝ) + |p.2.1| ^ (4 : ℝ) ≤
          (1 + K ^ (4 : ℝ)) * (1 + |z| ^ (4 : ℝ)) := by
        have := poly_le_ck (b := z) hyK
        linarith
      calc _ ≤ C * (1 + |z| ^ (4 : ℝ) + |p.2.1| ^ (4 : ℝ)) := hZ2.2
        _ ≤ C * ((1 + K ^ (4 : ℝ)) * (1 + |z| ^ (4 : ℝ))) := mul_le_mul_of_nonneg_left h' hC.le
        _ = _ := by ring
    have hZ10 := hZpos (min p.2.2.1 t) z t x p.2.2.2 (min_le_right p.2.2.1 t) hmin1 htI hβI
    have hZ20 := hZpos (min p.1 p.2.2.1) p.2.1 p.2.2.1 z p.2.2.2 (min_le_right p.1 p.2.2.1)
      hmin2 hrI hβI
    have hH1 : heat (t - p.2.2.1) (x - z) ≤
        c₀ * Real.exp (x ^ 2 / (4 * T)) * Real.exp (-(1 / (8 * T) * z ^ 2)) := by
      calc _ ≤ c₀ * Real.exp (-((x - z) ^ 2) / (4 * T)) := by
            rw [hc₀]
            exact heat_le_gauss_ck hδ hd1 hd1'
        _ ≤ c₀ * (Real.exp (x ^ 2 / (4 * T)) * Real.exp (-(1 / (8 * T) * z ^ 2))) :=
          mul_le_mul_of_nonneg_left (exp_shift_le_ck hT x z) hc₀0
        _ = _ := by ring
    have hH2 : heat (p.2.2.1 - p.1) (z - p.2.1) ≤
        c₀ * Real.exp (K ^ 2 / (4 * T)) * Real.exp (-(1 / (8 * T) * z ^ 2)) := by
      have hsq : p.2.1 ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs p.2.1]
        exact pow_le_pow_left₀ (abs_nonneg _) hyK 2
      calc _ ≤ c₀ * Real.exp (-((z - p.2.1) ^ 2) / (4 * T)) := by
            rw [hc₀]
            exact heat_le_gauss_ck hδ hd2 hd2'
        _ = c₀ * Real.exp (-((p.2.1 - z) ^ 2) / (4 * T)) := by ring_nf
        _ ≤ c₀ * (Real.exp (p.2.1 ^ 2 / (4 * T)) * Real.exp (-(1 / (8 * T) * z ^ 2))) :=
          mul_le_mul_of_nonneg_left (exp_shift_le_ck hT p.2.1 z) hc₀0
        _ ≤ c₀ * (Real.exp (K ^ 2 / (4 * T)) * Real.exp (-(1 / (8 * T) * z ^ 2))) := by
          gcongr
        _ = _ := by ring
    have hA1 : 0 ≤ c₀ * Real.exp (x ^ 2 / (4 * T)) * Real.exp (-(1 / (8 * T) * z ^ 2)) := by
      positivity
    have hA2 : 0 ≤ c₀ * Real.exp (K ^ 2 / (4 * T)) * Real.exp (-(1 / (8 * T) * z ^ 2)) := by
      positivity
    have hP : 0 ≤ C * (1 + K ^ (4 : ℝ)) * (1 + |z| ^ (4 : ℝ)) := by positivity
    have hG0 : 0 ≤ G p z := mul_nonneg (mul_nonneg (HeatKernel.heat_nonneg _ _) hZ10)
      (mul_nonneg (HeatKernel.heat_nonneg _ _) hZ20)
    rw [Real.norm_of_nonneg hG0]
    have hexp : Real.exp (-(1 / (8 * T) * z ^ 2)) * Real.exp (-(1 / (8 * T) * z ^ 2)) =
        Real.exp (-(1 / (4 * T) * z ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    calc G p z ≤ (c₀ * Real.exp (x ^ 2 / (4 * T)) * Real.exp (-(1 / (8 * T) * z ^ 2)) *
          (C * (1 + K ^ (4 : ℝ)) * (1 + |z| ^ (4 : ℝ)))) *
        (c₀ * Real.exp (K ^ 2 / (4 * T)) * Real.exp (-(1 / (8 * T) * z ^ 2)) *
          (C * (1 + K ^ (4 : ℝ)) * (1 + |z| ^ (4 : ℝ)))) :=
          mul_le_mul (mul_le_mul hH1 hZ1' hZ10 hA1) (mul_le_mul hH2 hZ2' hZ20 hA2)
            (mul_nonneg (HeatKernel.heat_nonneg _ _) hZ20) (mul_nonneg hA1 hP)
      _ = bound z := by
          simp only [bound, hM, ← hexp]
          ring
  -- Continuity of the right side by dominated convergence.
  have hIc : ContinuousAt (fun p => ∫ z, G p z) ((s, y, r, β) : ℝ × ℝ × ℝ × ℝ) := by
    refine continuousAt_of_dominated
      (Eventually.of_forall fun p => (hGc p).aestronglyMeasurable) hbd hbound_int
      (Eventually.of_forall fun z => ?_)
    have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => heat (t - p.2.2.1) (x - z))
        (s, y, r, β) :=
      (continuousAt_heat_ck (ξ₀ := x - z) (sub_pos.2 hrt)).comp
        (x := ((s, y, r, β) : ℝ × ℝ × ℝ × ℝ))
        (f := fun p : ℝ × ℝ × ℝ × ℝ => (t - p.2.2.1, x - z)) (by fun_prop)
    have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => heat (p.2.2.1 - p.1) (z - p.2.1))
        (s, y, r, β) :=
      (continuousAt_heat_ck (ξ₀ := z - y) (sub_pos.2 hsr)).comp
        (x := ((s, y, r, β) : ℝ × ℝ × ℝ × ℝ))
        (f := fun p : ℝ × ℝ × ℝ × ℝ => (p.2.2.1 - p.1, z - p.2.1)) (by fun_prop)
    have h3 := continuous_field_ck (Z ω) (fun p : ℝ × ℝ × ℝ × ℝ => (min p.2.2.1 t, z, t, x))
      (by fun_prop) (fun p => min_le_right p.2.2.1 t) (fun p => p.2.2.2) (by fun_prop)
    have h4 := continuous_field_ck (Z ω)
      (fun p : ℝ × ℝ × ℝ × ℝ => (min p.1 p.2.2.1, p.2.1, p.2.2.1, z))
      (by fun_prop) (fun p => min_le_right p.1 p.2.2.1) (fun p => p.2.2.2) (by fun_prop)
    exact (h1.mul h3.continuousAt).mul (h2.mul h4.continuousAt)
  -- The identity on the dense set passes to `(s, y, r, β)`.
  have : (𝓝[S] ((s, y, r, β) : ℝ × ℝ × ℝ × ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have heq : L (s, y, r, β) = ∫ z, G (s, y, r, β) z :=
    tendsto_nhds_unique ((hLc.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall hS)) (hIc.tendsto.mono_left nhdsWithin_le_nhds)
  have hint : Integrable (G (s, y, r, β)) :=
    hbound_int.mono' (hGc _).aestronglyMeasurable hbd.self_of_nhds
  have hGp : ∀ z : ℝ, G (s, y, r, β) z =
      (heat (t - r) (x - z) * Z ω (⟨(r, z, t, x), hrt.le⟩, β)) *
      (heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hsr.le⟩, β)) :=
    hG (s, y, r, β) hsr hrt
  have hL0 : heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), (hsr.trans hrt).le⟩, β) =
      L (s, y, r, β) := (hL (s, y, r, β) (hsr.trans hrt)).symm
  exact ⟨hint.congr (Eventually.of_forall hGp),
    hL0.trans (heq.trans (integral_congr_ae (Eventually.of_forall hGp)))⟩

end GreensCDRP
end
