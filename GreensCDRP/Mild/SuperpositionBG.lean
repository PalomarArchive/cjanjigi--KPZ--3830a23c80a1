module

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.WithDensity
import GreensCDRP.Setting.GreenFunction
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.MeasureTheory.FiniteWeightedFubini
import GreensCDRP.Mild.FieldMeasurable
import GreensCDRP.Mild.SecondMoment
import GreensCDRP.Mild.SuperpositionMeasurable
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.Walsh.Defs
import GreensCDRP.Walsh.IndepFactorization
import GreensCDRP.Walsh.IntegralExistsUnique
import GreensCDRP.Walsh.PullOut
import GreensCDRP.WalshChaos.RnFieldIntegrand
import GreensCDRP.WalshChaos.RnFieldMeasurable
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import GreensCDRP.InitialConditions.HeatConvolution
import GreensCDRP.WalshChaos.RnFieldCommonEvent

/-!
# The superposition is a mild solution for Bertini–Giacomin data, given positivity

Interface of helper item F6 (Run 035 plan revision 2.1, §4.5, row F6; plan §5.4 (g); proof
deviation PD2). Let `W` be a white noise, `Z` a continuous modification of the normalized chaos
series that is positive at every point almost surely, `(G_t)_{t ≥ s}` a filtration compatible with
`W` from `s`, and `X₀` a `G_s`-measurable random continuous function with `X₀ ≥ 0` and
`X₀(z) dz ∈ ICM` almost surely, and `sup_r e^{−a|r|} E[X₀(r)²] < ∞` for some `a > 0` (`eq:BGcond`
at `p = 2`). Then almost surely `z ↦ ρ(t − s, x − z) X₀(z)` is integrable for all `t > s` and `x`,
and every `V` equal to the real value of the superposition `Z_β(t,x | s; X₀(z) dz)` for `t > s`
is a mild solution of `eq:genmild` in the class `IsMildSolution`, with initial term
`J₀(t,x) = ∫ ρ(t − s, x − z) X₀(z) dz`. This is the existence half of `lem:uniq` under
`eq:BGcond`, conditional on positivity: the premise is conjunct (iv) of the frozen
`exists_regular_normalizedGreenField`, which the provider of `superposition_isMildSolution_and_ae_continuousOn_Ioi_of_exponentially_bounded_initial_moments`
discharges with `isNormalizedGreenField_ae_eq_of_same_noise`.

Route: the first two clauses of the class from F4; the Walsh integral from W6; the integrands
`X₀(y) F_y`, with `F_y` the integrand of the field from `(s, y)`, lie in `𝒫₂` by X6b (`β ≠ 0`) or
V5 (c) (`β = 0`, where the field is `1`) and the pull-out F3, and their norms factor by F3b
(`G_s` is independent of the noise after `s`); V5 bounds `‖F_y‖`, and `eq:BGcond` at `p = 2`
gives a finite Gaussian weight with an exponential envelope (amended D4). For `β ≠ 0`,
apply finite weighted stochastic Fubini; for `β = 0`, use the closed-subspace membership step.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

/-- `e^{b|y|} ρ(u, x − y)` is Lebesgue integrable in `y`, for `u > 0`. -/
private lemma integrable_exp_abs_mul_heat {u : ℝ} (hu : 0 < u) (b x : ℝ) :
    Integrable (fun y : ℝ => Real.exp (b * |y|) * heat u (x - y)) := by
  set c : ℝ := 1 / (4 * u) with hc
  have hc0 : 0 < c := by positivity
  have hi := (integrable_exp_neg_mul_sq (half_pos hc0)).const_mul
    ((Real.sqrt (2 * Real.pi * u))⁻¹ * Real.exp (x ^ 2 / (2 * u)) *
      Real.exp (b ^ 2 / (2 * c)))
  refine hi.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).measurable.mul
    (measurable_heat.comp (f := fun y : ℝ => (u, x - y)) (by fun_prop))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (HeatKernel.heat_nonneg _ _))]
  have hb : b * |y| + -(c * y ^ 2) ≤ b ^ 2 / (2 * c) + -(c / 2) * y ^ 2 := by
    have hy : |y| ^ 2 = y ^ 2 := sq_abs y
    rw [← hy]
    have key : b ^ 2 / (2 * c) + -(c / 2) * |y| ^ 2 - (b * |y| + -(c * |y| ^ 2)) =
        (c * |y| - b) ^ 2 / (2 * c) := by
      field_simp
      ring
    nlinarith [div_nonneg (sq_nonneg (c * |y| - b)) (by positivity : (0 : ℝ) ≤ 2 * c)]
  calc Real.exp (b * |y|) * heat u (x - y)
      ≤ Real.exp (b * |y|) * ((Real.sqrt (2 * Real.pi * u))⁻¹ * Real.exp (x ^ 2 / (2 * u)) *
          Real.exp (-(c * y ^ 2))) :=
        mul_le_mul_of_nonneg_left (HeatKernel.heat_le_gaussian_weight hu x y) (Real.exp_pos _).le
    _ = (Real.sqrt (2 * Real.pi * u))⁻¹ * Real.exp (x ^ 2 / (2 * u)) *
          Real.exp (b * |y| + -(c * y ^ 2)) := by
        rw [Real.exp_add]
        ring
    _ ≤ (Real.sqrt (2 * Real.pi * u))⁻¹ * Real.exp (x ^ 2 / (2 * u)) *
          Real.exp (b ^ 2 / (2 * c) + -(c / 2) * y ^ 2) := by
        gcongr
    _ = (Real.sqrt (2 * Real.pi * u))⁻¹ * Real.exp (x ^ 2 / (2 * u)) *
          Real.exp (b ^ 2 / (2 * c)) * Real.exp (-(c / 2) * y ^ 2) := by
        rw [Real.exp_add]
        ring

/-- A random continuous function is jointly measurable in `(ω, z)`. -/
private lemma measurable_continuousMap_eval' {Ω : Type*} [MeasurableSpace Ω]
    (X₀ : Ω → C(ℝ, ℝ)) (hX₀ : Measurable X₀) : Measurable (fun r : Ω × ℝ => X₀ r.1 r.2) := by
  have h : Measurable (Function.uncurry fun (z : ℝ) (ω : Ω) => X₀ ω z) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (X₀ ω).continuous)
      (fun z => (ContinuousMap.measurable_eval z).comp hX₀)
  exact h.comp measurable_swap

/-- The superposition integrand from `(s, y)` is measurable for the noise after `s` (X5b), as
F3b asks. -/
private lemma measurable_noiseSigma_integrand {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hZ : IsNormalizedGreenField P W Z) (s y β t x : ℝ) :
    Measurable[MeasurableSpace.prod (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s))
      inferInstance] (fun p : Ω × (ℝ × ℝ) =>
        (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 * heat (t - p.2.1) (x - p.2.2) *
          (if h : s < p.2.1 then
            heat (p.2.1 - s) (p.2.2 - y) * Z p.1 (⟨(s, y, p.2.1, p.2.2), h.le⟩, β) else 0)) := by
  have hZd := measurable_noiseSigma_top_rnField_dite P W Z hZ s y β
  have hdet : Measurable (fun q : ℝ × ℝ =>
      (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 * heat (t - q.1) (x - q.2) *
        heat (q.1 - s) (q.2 - y)) :=
    (((Measurable.indicator measurable_const measurableSet_Ioo).comp
      (f := fun q : ℝ × ℝ => q.1) measurable_fst).mul
      (measurable_heat.comp (f := fun q : ℝ × ℝ => (t - q.1, x - q.2)) (by fun_prop))).mul
      (measurable_heat.comp (f := fun q : ℝ × ℝ => (q.1 - s, q.2 - y)) (by fun_prop))
  have hd : Measurable[MeasurableSpace.prod (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s))
      inferInstance] (fun p : Ω × (ℝ × ℝ) =>
        (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 * heat (t - p.2.1) (x - p.2.2) *
          heat (p.2.1 - s) (p.2.2 - y)) := hdet.comp measurable_snd
  convert hd.mul hZd using 1
  funext p
  rw [Pi.mul_apply]
  by_cases h : s < p.2.1
  · simp only [h, ↓reduceDIte]
    ring
  · simp only [h, ↓reduceDIte, mul_zero]

/-- On a realization with `Z > 0` and `X₀ ≥ 0`, the real value of the superposition against
`X₀(z) dz` is the Bochner integral of `ρ Z X₀`. -/
private lemma superposition_withDensity_toReal_eq_integral (Zω : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (Xω : C(ℝ, ℝ)) (β s r z : ℝ) (hr : s < r) (hX : ∀ y : ℝ, 0 ≤ Xω y)
    (hpos : ∀ y : ℝ, 0 < Zω (⟨(s, y, r, z), hr.le⟩, β)) :
    (superposition Zω β s r z hr
      ((volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (Xω y)))).toReal =
      ∫ y, heat (r - s) (z - y) * Zω (⟨(s, y, r, z), hr.le⟩, β) * Xω y := by
  have hc : Continuous fun y : ℝ => Zω (⟨(s, y, r, z), hr.le⟩, β) :=
    Zω.continuous.comp (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
      continuous_const)
  have hm : Measurable fun y : ℝ => heat (r - s) (z - y) * Zω (⟨(s, y, r, z), hr.le⟩, β) :=
    (measurable_heat.comp (f := fun y : ℝ => (r - s, z - y)) (by fun_prop)).mul hc.measurable
  have hs : superposition Zω β s r z hr
      ((volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (Xω y))) =
      ∫⁻ y, ENNReal.ofReal (heat (r - s) (z - y) * Zω (⟨(s, y, r, z), hr.le⟩, β) * Xω y) := by
    refine (lintegral_withDensity_eq_lintegral_mul _ Xω.continuous.measurable.ennreal_ofReal
      hm.ennreal_ofReal).trans (lintegral_congr fun y => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hX y), mul_comm]
  rw [hs, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y =>
    mul_nonneg (mul_nonneg (HeatKernel.heat_nonneg _ _) (hpos y).le) (hX y))
    (hm.mul Xω.continuous.measurable).aestronglyMeasurable]

/-- The `eq:BGcond` case of `lem:uniq` (F6). Let `W` be a white noise, `Z` a continuous modification of the normalized chaos series
with `Z > 0` everywhere almost surely, `(G_t)_{t ≥ s}` compatible with `W` from `s`, and `X₀` a
`G_s`-measurable random continuous function with `X₀ ≥ 0` and `X₀(z) dz ∈ ICM` almost surely and
`sup_r e^{−a|r|} E[X₀(r)²] < ∞` for some `a > 0`. Then almost surely `ρ(t − s, x − ·) X₀` is
integrable for all `t > s` and `x`, and every `V` with `V(t,x) = Z_β(t,x | s; X₀(z) dz)` for
`t > s` is a mild solution for `G` in the class `IsMildSolution`, with initial term
`∫ ρ(t − s, x − z) X₀(z) dz`. -/
theorem superposition_isMildSolution_of_bgCond_of_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z)
    (hpos : ∀ᵐ ω ∂P, ∀ (s y t x β : ℝ) (h : s ≤ t), 0 < Z ω (⟨(s, y, t, x), h⟩, β))
    (s β : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (X₀ : Ω → C(ℝ, ℝ)) (hX₀ : Measurable[G s le_rfl] X₀)
    (hX₀pos : ∀ᵐ ω ∂P, ∀ z : ℝ, 0 ≤ X₀ ω z)
    (hX₀icm : ∀ᵐ ω ∂P,
      (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ ω z)) ∈ icm)
    (hBG : ∃ a : ℝ, 0 < a ∧
      (⨆ r : ℝ, ENNReal.ofReal (Real.exp (-(a * |r|))) * ∫⁻ ω, ‖X₀ ω r‖ₑ ^ (2 : ℝ) ∂P) < ⊤) :
    (∀ᵐ ω ∂P, ∀ (t : ℝ), s < t → ∀ x : ℝ,
      Integrable (fun z => heat (t - s) (x - z) * X₀ ω z)) ∧
      ∀ V : ℝ → ℝ → Ω → ℝ,
        (∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
          V t x ω = (superposition (Z ω) β s t x h
            ((volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ ω z)))).toReal) →
        IsMildSolution P W s G β (fun t x ω => ∫ z, heat (t - s) (x - z) * X₀ ω z) V := by
  have hX₀m : Measurable X₀ := hX₀.mono (hG.1 s le_rfl) le_rfl
  have hX₀2 : Measurable (fun r : Ω × ℝ => X₀ r.1 r.2) := measurable_continuousMap_eval' X₀ hX₀m
  -- (i): the initial term is finite, from `X₀(z) dz ∈ ICM`.
  have hint : ∀ᵐ ω ∂P, ∀ (t : ℝ), s < t → ∀ x : ℝ,
      Integrable (fun z => heat (t - s) (x - z) * X₀ ω z) := by
    filter_upwards [hX₀pos, hX₀icm] with ω h0 hicm t hst x
    have hi := HeatKernel.integrable_heat_of_mem_icm hicm (sub_pos.2 hst) x
    rw [integrable_withDensity_iff_integrable_smul' (X₀ ω).continuous.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    refine hi.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (h0 z)]
    ring
  refine ⟨hint, fun V hV => ⟨?_, ?_, ?_⟩⟩
  · -- Joint measurability (F4).
    have e : (fun q : Ω × Set.Ioi s × ℝ => V q.2.1 q.2.2 q.1) = fun q =>
        (superposition (Z q.1) β s (q.2.1 : ℝ) q.2.2 q.2.1.2
          ((volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ q.1 z)))).toReal :=
      funext fun q => hV q.2.1 q.2.1.2 q.2.2 q.1
    rw [e]
    exact (measurable_superposition_withDensity Z hZ.1 X₀ hX₀m β s).ennreal_toReal
  · -- Adaptedness (F4).
    intro t hst x
    have e : V t x = fun ω => (superposition (Z ω) β s t x hst
        ((volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ ω z)))).toReal :=
      funext (hV t hst x)
    rw [e]
    exact (measurable_superposition_withDensity_of_isNoiseCompatible P W Z hZ β s G hG X₀ hX₀ t x
      hst).ennreal_toReal
  obtain ⟨J, hJ⟩ := (existsUnique_isWalshIntegral_of_isNoiseCompatible Ω P W hW s G hG).exists
  refine ⟨J, hJ, fun t hst x => ?_⟩
  obtain ⟨K, -, hKf, hK⟩ := exists_field_secondMoment_bound P W hW β
  obtain ⟨a, ha, hM⟩ := hBG
  set M : ENNReal := ⨆ r : ℝ, ENNReal.ofReal (Real.exp (-(a * |r|))) *
    ∫⁻ ω, ‖X₀ ω r‖ₑ ^ (2 : ℝ) ∂P with hMdef
  -- `eq:BGcond` at `p = 2`: `E[X₀(y)²] ≤ M e^{a|y|}`.
  have hmom : ∀ y : ℝ, ∫⁻ ω, ‖X₀ ω y‖ₑ ^ 2 ∂P ≤ M * ENNReal.ofReal (Real.exp (a * |y|)) := by
    intro y
    have h1 := le_iSup (fun r : ℝ => ENNReal.ofReal (Real.exp (-(a * |r|))) *
      ∫⁻ ω, ‖X₀ ω r‖ₑ ^ (2 : ℝ) ∂P) y
    have h2 : ENNReal.ofReal (Real.exp (a * |y|)) * ENNReal.ofReal (Real.exp (-(a * |y|))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
    calc ∫⁻ ω, ‖X₀ ω y‖ₑ ^ 2 ∂P
        = ENNReal.ofReal (Real.exp (a * |y|)) * (ENNReal.ofReal (Real.exp (-(a * |y|))) *
            ∫⁻ ω, ‖X₀ ω y‖ₑ ^ (2 : ℝ) ∂P) := by
          rw [← mul_assoc, h2, one_mul]
          simp only [ENNReal.rpow_two]
      _ ≤ ENNReal.ofReal (Real.exp (a * |y|)) * M := by gcongr
      _ = M * ENNReal.ofReal (Real.exp (a * |y|)) := mul_comm _ _
  -- The integrands `F_y = X₀(y) H_y`, with `H_y` the X6b integrand from `(s, y)`.
  set H : ℝ → Ω × (ℝ × ℝ) → ℝ := fun y q =>
    (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.2.1 * heat (t - q.2.1) (x - q.2.2) *
      (if h : s < q.2.1 then
        heat (q.2.1 - s) (q.2.2 - y) * Z q.1 (⟨(s, y, q.2.1, q.2.2), h.le⟩, β)
      else 0) with hHdef
  set F : ℝ → Ω × (ℝ × ℝ) → ℝ := fun y q => X₀ q.1 y * H y q with hFdef
  have hHm : Measurable (Function.uncurry H) := measurable_integrand_family Z hZ.1 s β t x
  have hF : Measurable (Function.uncurry F) :=
    (hX₀2.comp (f := fun p : ℝ × (Ω × (ℝ × ℝ)) => (p.2.1, p.1)) (by fun_prop)).mul hHm
  have hξ : ∀ y : ℝ, Measurable[G s le_rfl] (fun ω => X₀ ω y) :=
    fun y => (ContinuousMap.measurable_eval y).comp hX₀
  -- F3b: `‖X₀(y) H_y‖² = E[X₀(y)²] ‖H_y‖²`.
  have hnorm : ∀ y : ℝ, ∫⁻ q, ‖F y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ))) =
      (∫⁻ ω, ‖X₀ ω y‖ₑ ^ 2 ∂P) * ∫⁻ q, ‖H y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ))) :=
    fun y => lintegral_enorm_mul_sq_eq_of_indep P W hW.1 s (hG.1 s le_rfl) (hG.2.2.2 s le_rfl)
      (fun ω => X₀ ω y) (hξ y) (H y) (measurable_noiseSigma_integrand P W Z hZ s y β t x)
  -- V5 (b): `‖H_y‖² ≤ ρ(t − s, x − y)² K(t − s)`.
  have hHb : ∀ y : ℝ, ∫⁻ q, ‖H y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ))) ≤
      ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * K (t - s) := by
    intro y
    refine le_of_eq_of_le (lintegral_congr fun q => ?_) (hK Z hZ s y t x hst).2
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hFb : ∀ y : ℝ, ∫⁻ q, ‖F y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ))) ≤
      (M * K (t - s)) *
        ENNReal.ofReal ((Real.exp (a / 2 * |y|) * heat (t - s) (x - y)) ^ 2) := by
    intro y
    rw [hnorm y]
    calc (∫⁻ ω, ‖X₀ ω y‖ₑ ^ 2 ∂P) * ∫⁻ q, ‖H y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ)))
        ≤ (M * ENNReal.ofReal (Real.exp (a * |y|))) *
            (ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * K (t - s)) :=
          mul_le_mul' (hmom y) (hHb y)
      _ = (M * K (t - s)) * (ENNReal.ofReal (Real.exp (a * |y|)) *
            ENNReal.ofReal (heat (t - s) (x - y) ^ 2)) := by ring
      _ = _ := by
          have h2 : ((2 : ℕ) : ℝ) * (a / 2 * |y|) = a * |y| := by
            push_cast
            ring
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul, h2]
  have hMK : M * K (t - s) ≠ ⊤ := (ENNReal.mul_lt_top hM (hKf _)).ne
  have hA : (M * K (t - s)) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hMK).ne
  have hw := integrable_exp_abs_mul_heat (sub_pos.2 hst) (a / 2) x
  have hwlt : ∫⁻ y, ENNReal.ofReal (Real.exp (a / 2 * |y|) * heat (t - s) (x - y)) < ⊤ :=
    lt_of_eq_of_lt (lintegral_congr fun y => by
      rw [Real.enorm_of_nonneg (mul_nonneg (Real.exp_pos _).le (HeatKernel.heat_nonneg _ _))]) hw.2
  -- D4, lem:uniq (1984–2000): the second-moment envelope augments the Gaussian weight.
  have hweight : Measurable (fun y => Real.exp (a / 2 * |y|) * heat (t - s) (x - y)) :=
    (by fun_prop : Measurable (fun y : ℝ => Real.exp (a / 2 * |y|))).mul
      (measurable_heat.comp (f := fun y : ℝ => (t - s, x - y)) (by fun_prop))
  have hweightpos (y : ℝ) : 0 < Real.exp (a / 2 * |y|) * heat (t - s) (x - y) := by
    apply mul_pos (Real.exp_pos _)
    delta heat
    rw [Set.indicator_of_mem (Set.mem_Ioi.2 (sub_pos.2 hst)), mul_one]
    exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) (Real.exp_pos _)
  have hbound : ∀ y : ℝ,
      (∫⁻ q, ‖F y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ)))) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.exp (a / 2 * |y|) * heat (t - s) (x - y)) *
          (M * K (t - s)) ^ (1 / 2 : ℝ) := by
    intro y
    rw [mul_comm]
    refine (ENNReal.rpow_le_rpow (hFb y) (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_pow
      (mul_nonneg (Real.exp_pos _).le (HeatKernel.heat_nonneg _ _))]
    congr 1
    simpa using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide)
      (ENNReal.ofReal (Real.exp (a / 2 * |y|) * heat (t - s) (x - y)))
  have hL1 : ∫⁻ y, (∫⁻ q, ‖F y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ)))) ^ (1 / 2 : ℝ)
      < ⊤ := by
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (a / 2 * |y|) * heat (t - s) (x - y)) *
          (M * K (t - s)) ^ (1 / 2 : ℝ) := lintegral_mono hbound
      _ = (∫⁻ y, ENNReal.ofReal (Real.exp (a / 2 * |y|) * heat (t - s) (x - y))) *
          (M * K (t - s)) ^ (1 / 2 : ℝ) := lintegral_mul_const' _ _ hA
      _ < ⊤ := ENNReal.mul_lt_top hwlt hA.lt_top
  -- `X₀(y) X ∈ L²` whenever `X ∈ 𝒫₂` has class `H_y` (F3's hypothesis).
  have hξX : ∀ (y : ℝ) (Xy : walshDomain P s G),
      ((Xy : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] H y →
      MemLp (fun q : Ω × (ℝ × ℝ) => X₀ q.1 y *
        ((Xy : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) q) 2
        (P.prod (volume : Measure (ℝ × ℝ))) := by
    intro y Xy hXy
    have hm : AEStronglyMeasurable (fun q : Ω × (ℝ × ℝ) => X₀ q.1 y *
        ((Xy : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) q)
        (P.prod (volume : Measure (ℝ × ℝ))) :=
      (((hξ y).mono (hG.1 s le_rfl) le_rfl).comp (f := fun q : Ω × (ℝ × ℝ) => q.1)
        measurable_fst).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    refine (memLp_two_iff_integrable_sq hm).2 ⟨hm.pow 2, ?_⟩
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_)
      ((hFb y).trans_lt (ENNReal.mul_lt_top hMK.lt_top ENNReal.ofReal_lt_top))
    filter_upwards [hXy] with q hq
    rw [hq, ← enorm_pow]
  rcases eq_or_ne β 0 with hβ | hβ
  · -- `β = 0`: the field is `1`; V5 (c) at `δ_y`, F3, and the membership half of F2.
    subst hβ
    have hE := (isRnField_ae_zero_eq_one P W Z hZ).mono fun ω hω y r z h => hω s y r z h
    have hFD : ∀ᵐ y ∂(volume : Measure ℝ), ∃ X' : walshDomain P s G,
        ((X' : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] F y := by
      refine Filter.Eventually.of_forall fun y => ?_
      obtain ⟨-, Xy, hXy⟩ := exists_walshDomain_heat_mul_integral_heat P W hW s G J hJ
        (Measure.dirac y) t x (by rw [lintegral_dirac]; exact ENNReal.ofReal_lt_top)
      have hXyH : ((Xy : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] H y := by
        filter_upwards [hXy, Measure.quasiMeasurePreserving_fst.ae hE] with p h1 h2
        rw [h1, integral_dirac]
        simp only [hHdef]
        by_cases hr : s < p.2.1
        · simp only [hr, ↓reduceDIte, h2 y p.2.1 p.2.2 hr.le, mul_one]
        · rw [Set.indicator_of_notMem (fun hm => hr hm.1)]
          simp only [zero_mul]
      obtain ⟨X', h1, -⟩ := exists_walshDomain_mul_of_measurable P W s G hG J hJ _ (hξ y) Xy
        (hξX y Xy hXyH)
      refine ⟨X', ?_⟩
      filter_upwards [h1, hXyH] with q hq1 hq2
      rw [hq1, hq2]
    obtain ⟨-, Xc, hXc⟩ := exists_integral_mem_of_isClosed
      (P.prod (volume : Measure (ℝ × ℝ))) (walshDomain P s G)
      (isClosed_walshDomain P s G) volume F hF hFD hL1
    refine ⟨Xc, ?_, ?_⟩
    · filter_upwards [hXc, Measure.quasiMeasurePreserving_fst.ae hE,
        Measure.quasiMeasurePreserving_fst.ae hX₀pos] with q h1 h2 h3
      rw [h1]
      by_cases hr : q.2.1 ∈ Set.Ioo s t
      · have hsr : s < q.2.1 := hr.1
        rw [hV q.2.1 hsr q.2.2 q.1, superposition_withDensity_toReal_eq_integral (Z q.1) (X₀ q.1)
          0 s q.2.1 q.2.2 hsr h3 (fun y => by rw [h2 y q.2.1 q.2.2 hsr.le]; exact one_pos),
          ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [hFdef, hHdef, Set.indicator_of_mem hr, hsr, ↓reduceDIte]
        ring
      · simp only [hFdef, hHdef, Set.indicator_of_notMem hr, zero_mul, mul_zero, integral_zero]
    · filter_upwards [hE, hX₀pos] with ω h2 h3
      rw [hV t hst x ω, superposition_withDensity_toReal_eq_integral (Z ω) (X₀ ω) 0 s t x hst h3
        (fun y => by rw [h2 y t x hst.le]; exact one_pos), zero_mul, add_zero]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [h2 y t x hst.le, mul_one]
  · -- `β ≠ 0`: X6b, F3, and finite weighted stochastic Fubini.
    set Ψ : ℝ → Ω → ℝ := fun y ω => X₀ ω y * (β⁻¹ *
      (greenFunction (Z ω) β s y t x hst - heat (t - s) (x - y)))
      with hΨdef
    have hΨ : Measurable (Function.uncurry Ψ) := by
      have hz := (measurable_field_initialPoint Z hZ.1 s t x β hst.le).comp
        (f := fun p : ℝ × Ω => (p.2, p.1)) measurable_swap
      have hh := measurable_heat.comp (f := fun p : ℝ × Ω => (t - s, x - p.1)) (by fun_prop)
      exact (hX₀2.comp (f := fun p : ℝ × Ω => (p.2, p.1)) measurable_swap).mul
        (measurable_const.mul ((hh.mul hz).sub hh))
    have hFD : ∀ᵐ y ∂(volume : Measure ℝ), ∃ X' : walshDomain P s G,
        ((X' : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] F y ∧ (J X' : Ω → ℝ) =ᵐ[P] Ψ y := by
      refine Filter.Eventually.of_forall fun y => ?_
      obtain ⟨Xy, h1, h2⟩ :=
        exists_walshDomain_heat_mul_rnField P W Z hZ s G hG J hJ y β hβ t x hst
      obtain ⟨X', h3, h4⟩ := exists_walshDomain_mul_of_measurable P W s G hG J hJ _ (hξ y) Xy
        (hξX y Xy h1)
      refine ⟨X', ?_, ?_⟩
      · filter_upwards [h3, h1] with q hq1 hq2
        rw [hq1, hq2]
      · filter_upwards [h4, h2] with ω hω1 hω2
        rw [hω1]
        simp only [hΨdef, greenFunction, normalizedGreen]
        rw [hω2, add_sub_cancel_left, ← mul_assoc β⁻¹, inv_mul_cancel₀ hβ, one_mul]
    obtain ⟨-, hΨi, Xc, hXc, hJXc⟩ := exists_integral_mem_of_isometry_of_weight P
      (walshDomain P s G) (isClosed_walshDomain P s G) J volume
      (fun y => Real.exp (a / 2 * |y|) * heat (t - s) (x - y)) hweight hweightpos hwlt
      F hF Ψ hΨ hFD _ hA.lt_top (Filter.Eventually.of_forall hbound)
    refine ⟨Xc, ?_, ?_⟩
    · filter_upwards [hXc, Measure.quasiMeasurePreserving_fst.ae hpos,
        Measure.quasiMeasurePreserving_fst.ae hX₀pos] with q h1 h2 h3
      rw [h1]
      by_cases hr : q.2.1 ∈ Set.Ioo s t
      · have hsr : s < q.2.1 := hr.1
        rw [hV q.2.1 hsr q.2.2 q.1, superposition_withDensity_toReal_eq_integral (Z q.1) (X₀ q.1)
          β s q.2.1 q.2.2 hsr h3 (fun y => h2 s y q.2.1 q.2.2 β hsr.le), ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [hFdef, hHdef, Set.indicator_of_mem hr, hsr, ↓reduceDIte]
        ring
      · simp only [hFdef, hHdef, Set.indicator_of_notMem hr, zero_mul, mul_zero, integral_zero]
    · filter_upwards [hJXc, hΨi, hpos, hX₀pos, hint] with ω h1 h2 h3 h4 h5
      rw [h1, hV t hst x ω, superposition_withDensity_toReal_eq_integral (Z ω) (X₀ ω) β s t x hst
        h4 (fun y => h3 s y t x β hst.le)]
      have e : (fun y => heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), hst.le⟩, β) * X₀ ω y) =
          fun y => heat (t - s) (x - y) * X₀ ω y + β * Ψ y ω := by
        funext y
        simp only [hΨdef, greenFunction, normalizedGreen]
        rw [mul_left_comm β, ← mul_assoc β, mul_inv_cancel₀ hβ, one_mul]
        ring
      rw [e, integral_add (h5 t hst x) (h2.const_mul β), integral_const_mul]

end GreensCDRP

end
