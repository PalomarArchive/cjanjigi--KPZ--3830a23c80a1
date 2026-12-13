module

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
import GreensCDRP.Setting.GreenFunction
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.MeasureTheory.FiniteWeightedFubini
import GreensCDRP.Mild.FieldMeasurable
import GreensCDRP.Mild.SecondMoment
import GreensCDRP.Mild.SuperpositionMeasurable
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.Walsh.Defs
import GreensCDRP.Walsh.IntegralExistsUnique
import GreensCDRP.WalshChaos.RnFieldIntegrand
import GreensCDRP.InitialConditions.HeatConvolution
import GreensCDRP.WalshChaos.RnFieldCommonEvent

/-!
# The superposition is a mild solution for Chen–Dalang data, given positivity

Interface of helper item F5 (Run 035 plan revision 2.1, §4.5, row F5; proof deviation PD2).
Let `W` be a white noise, `Z` a continuous modification of the normalized chaos series that is
positive at every point almost surely, `(G_t)_{t ≥ s}` a filtration compatible with `W` from `s`,
and `X ∈ ICM` non-random. Then `z ↦ ρ(t − s, x − z)` is `X`-integrable for `t > s`, and every
`V` equal to the real value of the superposition `Z_β(t,x | s; X)` for `t > s` is a mild
solution of `eq:genmild` in the class `IsMildSolution`, with initial term
`J₀(t,x) = ∫ ρ(t − s, x − z) X(dz)`. This is the existence half of `lem:uniq` under
`eq:CDcond`, conditional on positivity: the premise is conjunct (iv) of the frozen
`exists_regular_normalizedGreenField`, which the provider of `superposition_isMildSolution_of_mem_icm`
discharges with `isNormalizedGreenField_ae_eq_of_same_noise`.

Route: the first two clauses of the class from F4; the Walsh integral from W6; for `β ≠ 0`,
stochastic Fubini under the finite heat-kernel weighted measure (amended D4), with the
integrands of X6b, their second moments from V5 and the Gaussian integrability of `X`; for `β = 0`, the field is `1` and V5 (c) puts the
deterministic integrand in `𝒫₂`.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

/-- On a positive realization, the real value of the superposition is the Bochner integral. -/
private lemma superposition_toReal_eq_integral (Zω : C(↥timeOrderedQuadruples × ℝ, ℝ)) (β s r z : ℝ)
    (hr : s < r) (μ : Measure ℝ) (hpos : ∀ y : ℝ, 0 < Zω (⟨(s, y, r, z), hr.le⟩, β)) :
    (superposition Zω β s r z hr μ).toReal =
      ∫ y, heat (r - s) (z - y) * Zω (⟨(s, y, r, z), hr.le⟩, β) ∂μ := by
  have hc : Continuous fun y : ℝ => Zω (⟨(s, y, r, z), hr.le⟩, β) :=
    Zω.continuous.comp (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
      continuous_const)
  exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y =>
    mul_nonneg (HeatKernel.heat_nonneg _ _) (hpos y).le)
    ((measurable_heat.comp (f := fun y : ℝ => (r - s, z - y)) (by fun_prop)).mul
      hc.measurable).aestronglyMeasurable).symm

/-- The `eq:CDcond` case of `lem:uniq` (F5). Let `W` be a white noise, `Z` a continuous modification of the normalized chaos series
with `Z > 0` everywhere almost surely, `(G_t)_{t ≥ s}` compatible with `W` from `s`, and
`X ∈ ICM`. Then `ρ(t − s, x − ·)` is `X`-integrable for `t > s`, and every `V` with
`V(t,x) = Z_β(t,x | s; X)` for `t > s` is a mild solution for `G` in the class
`IsMildSolution`, with initial term `∫ ρ(t − s, x − z) X(dz)`. -/
theorem superposition_isMildSolution_of_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z)
    (hpos : ∀ᵐ ω ∂P, ∀ (s y t x β : ℝ) (h : s ≤ t), 0 < Z ω (⟨(s, y, t, x), h⟩, β))
    (s β : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (X : Measure ℝ) (hX : X ∈ icm) :
    (∀ (t : ℝ), s < t → ∀ x : ℝ, Integrable (fun z => heat (t - s) (x - z)) X) ∧
      ∀ V : ℝ → ℝ → Ω → ℝ,
        (∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
          V t x ω = (superposition (Z ω) β s t x h X).toReal) →
        IsMildSolution P W s G β (fun t x _ => ∫ z, heat (t - s) (x - z) ∂X) V := by
  have hXs : SigmaFinite X := sigmaFinite_of_mem_icm_union_zero (Or.inl hX)
  have hint : ∀ (t : ℝ), s < t → ∀ x : ℝ, Integrable (fun z => heat (t - s) (x - z)) X :=
    fun t hst x => HeatKernel.integrable_heat_of_mem_icm hX (sub_pos.2 hst) x
  have hlt : ∀ (t : ℝ), s < t → ∀ x : ℝ,
      ∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y)) ∂X < ⊤ := by
    intro t hst x
    refine lt_of_eq_of_lt (lintegral_congr fun y => ?_) (hint t hst x).2
    rw [Real.enorm_of_nonneg (HeatKernel.heat_nonneg _ _)]
  refine ⟨hint, fun V hV => ⟨?_, ?_, ?_⟩⟩
  · -- Joint measurability (F4).
    have e : (fun q : Ω × Set.Ioi s × ℝ => V q.2.1 q.2.2 q.1) = fun q =>
        (superposition (Z q.1) β s (q.2.1 : ℝ) q.2.2 q.2.1.2 X).toReal :=
      funext fun q => hV q.2.1 q.2.1.2 q.2.2 q.1
    rw [e]
    exact (measurable_superposition Z hZ.1 β s X).ennreal_toReal
  · -- Adaptedness (F4).
    intro t hst x
    have e : V t x = fun ω => (superposition (Z ω) β s t x hst X).toReal := funext (hV t hst x)
    rw [e]
    exact (measurable_superposition_of_isNoiseCompatible P W Z hZ β s G hG X t x
      hst).ennreal_toReal
  obtain ⟨J, hJ⟩ := (existsUnique_isWalshIntegral_of_isNoiseCompatible Ω P W hW s G hG).exists
  refine ⟨J, hJ, fun t hst x => ?_⟩
  rcases eq_or_ne β 0 with hβ | hβ
  · -- `β = 0`: the field is `1`, and the deterministic integrand is in `𝒫₂` (V5 (c)).
    subst hβ
    obtain ⟨-, Xc, hXc⟩ :=
      exists_walshDomain_heat_mul_integral_heat P W hW s G J hJ X t x (hlt t hst x)
    have hE := (isRnField_ae_zero_eq_one P W Z hZ).mono fun ω hω y r z h => hω s y r z h
    have hVr : ∀ ω : Ω, (∀ (y r z : ℝ) (h : s ≤ r), Z ω (⟨(s, y, r, z), h⟩, 0) = 1) →
        ∀ (r : ℝ) (hr : s < r) (z : ℝ), V r z ω = ∫ y, heat (r - s) (z - y) ∂X := by
      intro ω hω r hr z
      rw [hV r hr z ω, superposition_toReal_eq_integral (Z ω) 0 s r z hr X
        (fun y => by rw [hω y r z hr.le]; exact one_pos)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [hω y r z hr.le, mul_one]
    refine ⟨Xc, ?_, ?_⟩
    · filter_upwards [hXc, Measure.quasiMeasurePreserving_fst.ae hE] with p h1 h2
      rw [h1]
      by_cases hr : p.2.1 ∈ Set.Ioo s t
      · rw [hVr p.1 h2 p.2.1 hr.1 p.2.2]
      · rw [Set.indicator_of_notMem hr, zero_mul, zero_mul, zero_mul]
    · filter_upwards [hE] with ω hω
      rw [hVr ω hω t hst x, zero_mul, add_zero]
  · -- `β ≠ 0`: finite weighted stochastic Fubini with the integrands of X6b.
    obtain ⟨K, -, hKf, hK⟩ := exists_field_secondMoment_bound P W hW β
    set F : ℝ → Ω × (ℝ × ℝ) → ℝ := fun y q =>
      (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.2.1 * heat (t - q.2.1) (x - q.2.2) *
        (if h : s < q.2.1 then
          heat (q.2.1 - s) (q.2.2 - y) * Z q.1 (⟨(s, y, q.2.1, q.2.2), h.le⟩, β)
        else 0) with hFdef
    set Ψ : ℝ → Ω → ℝ := fun y ω => β⁻¹ *
      (greenFunction (Z ω) β s y t x hst - heat (t - s) (x - y))
      with hΨdef
    have hF : Measurable (Function.uncurry F) := measurable_integrand_family Z hZ.1 s β t x
    have hΨ : Measurable (Function.uncurry Ψ) := by
      have hz := (measurable_field_initialPoint Z hZ.1 s t x β hst.le).comp
        (f := fun p : ℝ × Ω => (p.2, p.1)) measurable_swap
      have hh := measurable_heat.comp (f := fun p : ℝ × Ω => (t - s, x - p.1)) (by fun_prop)
      exact measurable_const.mul ((hh.mul hz).sub hh)
    have hFD : ∀ᵐ y ∂X, ∃ Xy : walshDomain P s G,
        ((Xy : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] F y ∧ (J Xy : Ω → ℝ) =ᵐ[P] Ψ y := by
      refine Filter.Eventually.of_forall fun y => ?_
      obtain ⟨Xy, h1, h2⟩ :=
        exists_walshDomain_heat_mul_rnField P W Z hZ s G hG J hJ y β hβ t x hst
      refine ⟨Xy, h1, ?_⟩
      filter_upwards [h2] with ω hω
      simp only [hΨdef, greenFunction, normalizedGreen]
      rw [hω, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hβ, one_mul]
    have hKt : K (t - s) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hKf _).ne).ne
    -- D4, lem:uniq (1984–2000): normalize by the heat kernel under its finite measure.
    have hw : Measurable (fun y => heat (t - s) (x - y)) :=
      measurable_heat.comp (f := fun y : ℝ => (t - s, x - y)) (by fun_prop)
    have hwpos (y : ℝ) : 0 < heat (t - s) (x - y) := by
      delta heat
      rw [Set.indicator_of_mem (Set.mem_Ioi.2 (sub_pos.2 hst)), mul_one]
      exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) (Real.exp_pos _)
    have hbound : ∀ y : ℝ,
        (∫⁻ q, ‖F y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ)))) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (heat (t - s) (x - y)) * K (t - s) ^ (1 / 2 : ℝ) := by
      intro y
      have hb := (hK Z hZ s y t x hst).2
      have e : ∫⁻ q, ‖F y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ))) =
          ∫⁻ q, ENNReal.ofReal ((F y q) ^ 2) ∂(P.prod (volume : Measure (ℝ × ℝ))) :=
        lintegral_congr fun q => by
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [e]
      calc (∫⁻ q, ENNReal.ofReal ((F y q) ^ 2) ∂(P.prod (volume : Measure (ℝ × ℝ)))) ^
            (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * K (t - s)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hb (by norm_num)
        _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_pow (HeatKernel.heat_nonneg _ _)]
          congr 1
          simpa using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide)
            (ENNReal.ofReal (heat (t - s) (x - y)))
    obtain ⟨-, hΨi, Xc, hXc, hJXc⟩ := exists_integral_mem_of_isometry_of_weight P
      (walshDomain P s G) (isClosed_walshDomain P s G) J X
      (fun y => heat (t - s) (x - y)) hw hwpos (hlt t hst x)
      F hF Ψ hΨ hFD _ hKt.lt_top (Filter.Eventually.of_forall hbound)
    refine ⟨Xc, ?_, ?_⟩
    · -- The class integrand: `∫ F_y X(dy) = 1_{(s,t)}(r) ρ(t − r, x − z) V(r, z)`.
      filter_upwards [hXc, Measure.quasiMeasurePreserving_fst.ae hpos] with q h1 h2
      rw [h1]
      by_cases hr : q.2.1 ∈ Set.Ioo s t
      · have hsr : s < q.2.1 := hr.1
        simp only [hFdef, Set.indicator_of_mem hr, hsr, ↓reduceDIte]
        rw [integral_const_mul, hV q.2.1 hsr q.2.2 q.1,
          superposition_toReal_eq_integral (Z q.1) β s q.2.1 q.2.2 hsr X
            (fun y => h2 s y q.2.1 q.2.2 β hsr.le)]
      · simp only [hFdef, Set.indicator_of_notMem hr, zero_mul, integral_zero]
    · -- The equation at `(t, x)`.
      filter_upwards [hJXc, hΨi, hpos] with ω h1 h2 h3
      rw [h1, hV t hst x ω, superposition_toReal_eq_integral (Z ω) β s t x hst X
        (fun y => h3 s y t x β hst.le)]
      have e : (fun y => heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), hst.le⟩, β)) =
          fun y => heat (t - s) (x - y) + β * Ψ y ω := by
        funext y
        simp only [hΨdef, greenFunction, normalizedGreen]
        rw [← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
        ring
      rw [e, integral_add (hint t hst x) (h2.const_mul β), integral_const_mul]

end GreensCDRP

end
