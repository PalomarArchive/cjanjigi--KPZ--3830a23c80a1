module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.Analysis.HeatSquareOneStep
import GreensCDRP.MeasureTheory.MinkowskiIntegral
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.Chaos.Law.Root
import GreensCDRP.WalshChaos.ChaosSumMoment
import GreensCDRP.Walsh.MeanZeroDeterministic
import GreensCDRP.Mild.FieldMeasurable

/-!
# Uniform second moments of the field and of the superposition integrand

The second-moment input to `lem:uniq` follows `lem:mombd`, `lem:cov`, and `lem:int1`.
* For every `β` there is one monotone finite `K`, chosen before the field `Z` and the points
  `s, y, t, x`, such that for every continuous modification `Z` of the normalized chaos series
  and `s < t`, `E[(ρ(t − s, x − y) Z((s, y, t, x), β))²] ≤ ρ(t − s, x − y)² K(t − s)`, and the
  superposition integrand `F_y = 1_{(s,t)}(r) ρ(t − r, x − z) ρ(r − s, z − y) Z((s, y, r, z), β)`
  satisfies `‖F_y‖²_{L²(ℙ ⊗ dr dz)} ≤ ρ(t − s, x − y)² K(t − s)`. The pointwise estimate uses the root law
  and `eq:momexp`. The bound on `F_y` is the one-step identity V2 at `γ = 0`.
* (c) For a measure `μ` with `∫ ρ(t − s, x − y) μ(dy) < ∞`, the deterministic integrand
  `1_{(s,t)}(r) ρ(t − r, x − z) ∫ ρ(r − s, z − y) μ(dy)` lies in the Walsh domain `𝒫₂`: it is
  square integrable by Minkowski's inequality (F1) and V2 at `γ = 0`, and deterministic
  integrands vanishing before `s` lie in `𝒫₂` (W7). This is the `β = 0` integrand of the
  superposition (items F5 and F6).
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- Comparison of two heat kernels: `ρ(a, z − y) ≤ C ρ(b, x − y)` for `0 < a < b`, with
`C = √(2πb)/√(2πa) · e^{(x−z)²/(2(b−a))}`, since
`(x−z)²/(b−a) − (x−y)²/b + (z−y)²/a = (a(x−y) − b(z−y))²/(ab(b−a)) ≥ 0`. -/
private lemma heat_le_const_mul_heat {a b : ℝ} (ha : 0 < a) (hab : a < b) (x z y : ℝ) :
    heat a (z - y) ≤ (Real.sqrt (2 * Real.pi * a))⁻¹ * Real.sqrt (2 * Real.pi * b) *
      Real.exp ((x - z) ^ 2 / (2 * (b - a))) * heat b (x - y) := by
  have hb : 0 < b := ha.trans hab
  have hsb : Real.sqrt (2 * Real.pi * b) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  delta heat
  rw [Set.indicator_of_mem (Set.mem_Ioi.2 ha), Set.indicator_of_mem (Set.mem_Ioi.2 hb),
    mul_one, mul_one]
  have e : (Real.sqrt (2 * Real.pi * a))⁻¹ * Real.sqrt (2 * Real.pi * b) *
      Real.exp ((x - z) ^ 2 / (2 * (b - a))) *
      ((Real.sqrt (2 * Real.pi * b))⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * b))) =
      (Real.sqrt (2 * Real.pi * a))⁻¹ *
        Real.exp ((x - z) ^ 2 / (2 * (b - a)) + -(x - y) ^ 2 / (2 * b)) := by
    rw [Real.exp_add]
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
  apply Real.exp_le_exp.2
  have hba : 0 < b - a := sub_pos.2 hab
  have key : ((x - z) ^ 2 / (2 * (b - a)) + -(x - y) ^ 2 / (2 * b)) - (-(z - y) ^ 2 / (2 * a)) =
      (a * (x - y) - b * (z - y)) ^ 2 / (2 * a * b * (b - a)) := by
    field_simp
    ring
  nlinarith [div_nonneg (sq_nonneg (a * (x - y) - b * (z - y)))
    (by positivity : (0 : ℝ) ≤ 2 * a * b * (b - a))]

/-- The field times the heat kernel from `(s, y)`, extended by `0` for `r ≤ s`, is jointly
measurable. -/
private lemma measurable_heat_mul_field_dite {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZm : Measurable Z) (s y β : ℝ) :
    Measurable (fun p : Ω × (ℝ × ℝ) =>
      if h : s < p.2.1 then
        heat (p.2.1 - s) (p.2.2 - y) * Z p.1 (⟨(s, y, p.2.1, p.2.2), h.le⟩, β)
      else 0) := by
  have hd := measurable_field_dite Z hZm s y β
  have e : (fun p : Ω × (ℝ × ℝ) =>
      if h : s < p.2.1 then
        heat (p.2.1 - s) (p.2.2 - y) * Z p.1 (⟨(s, y, p.2.1, p.2.2), h.le⟩, β)
      else 0) =
      fun p => heat (p.2.1 - s) (p.2.2 - y) *
        (if h : s < p.2.1 then Z p.1 (⟨(s, y, p.2.1, p.2.2), h.le⟩, β) else 0) := by
    funext p
    by_cases h : s < p.2.1
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte, mul_zero]
  rw [e]
  exact (measurable_heat.comp (f := fun p : Ω × (ℝ × ℝ) => (p.2.1 - s, p.2.2 - y))
    (by fun_prop)).mul hd

/-- The superposition integrand at `(t, x)` is jointly measurable. -/
private lemma measurable_integrand {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZm : Measurable Z) (s y β t x : ℝ) :
    Measurable (fun p : Ω × (ℝ × ℝ) =>
      (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 * heat (t - p.2.1) (x - p.2.2) *
        (if h : s < p.2.1 then
          heat (p.2.1 - s) (p.2.2 - y) * Z p.1 (⟨(s, y, p.2.1, p.2.2), h.le⟩, β)
        else 0)) :=
  (((Measurable.indicator measurable_const measurableSet_Ioo).comp
    (f := fun p : Ω × (ℝ × ℝ) => p.2.1) (by fun_prop)).mul
    (measurable_heat.comp (f := fun p : Ω × (ℝ × ℝ) => (t - p.2.1, x - p.2.2))
      (by fun_prop))).mul (measurable_heat_mul_field_dite Z hZm s y β)

/-- Tonelli for the superposition integrand: its squared norm is `∫_s^t ∫ ρ(t − r, x − z)² f`,
with `f` the second moment of the field times the heat kernel. -/
private lemma lintegral_integrand_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZm : Measurable Z) (s y β t x : ℝ) :
    ∫⁻ q, ENNReal.ofReal (((Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.2.1 *
        heat (t - q.2.1) (x - q.2.2) *
        (if h' : s < q.2.1 then
          heat (q.2.1 - s) (q.2.2 - y) * Z q.1 (⟨(s, y, q.2.1, q.2.2), h'.le⟩, β)
        else 0)) ^ 2) ∂(P.prod (volume : Measure (ℝ × ℝ))) =
      ∫⁻ r in Set.Ioo s t, ∫⁻ z, ENNReal.ofReal (heat (t - r) (x - z) ^ 2) *
        ∫⁻ ω, ENNReal.ofReal ((if h : s < r then
          heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), h.le⟩, β) else 0) ^ 2) ∂P := by
  have hD := measurable_heat_mul_field_dite Z hZm s y β
  have hF := measurable_integrand Z hZm s y β t x
  have hF2 : Measurable (fun q : Ω × (ℝ × ℝ) =>
      ENNReal.ofReal (((Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.2.1 *
        heat (t - q.2.1) (x - q.2.2) *
        (if h' : s < q.2.1 then
          heat (q.2.1 - s) (q.2.2 - y) * Z q.1 (⟨(s, y, q.2.1, q.2.2), h'.le⟩, β)
        else 0)) ^ 2)) := (hF.pow_const 2).ennreal_ofReal
  rw [lintegral_prod_symm' _ hF2, Measure.volume_eq_prod,
    lintegral_prod _ hF2.lintegral_prod_left'.aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ Set.Ioo s t
  · rw [Set.indicator_of_mem hr]
    refine lintegral_congr fun z => ?_
    have hDz : Measurable (fun ω : Ω => ENNReal.ofReal ((if h : s < r then
        heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), h.le⟩, β) else 0) ^ 2)) :=
      ((hD.comp (f := fun ω : Ω => (ω, (r, z))) (by fun_prop)).pow_const 2).ennreal_ofReal
    rw [← lintegral_const_mul _ hDz]
    refine lintegral_congr fun ω => ?_
    simp only [Set.indicator_of_mem hr, one_mul]
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  · rw [Set.indicator_of_notMem hr]
    refine (lintegral_congr fun z => ?_).trans lintegral_zero
    refine (lintegral_congr fun ω => ?_).trans lintegral_zero
    simp only [Set.indicator_of_notMem hr, zero_mul]
    simp

/-- The second-moment bounds used in `lem:uniq`, from `lem:mombd` and `lem:int1`. For a white noise `W` and every `β` there is a monotone finite `K` such that for
every continuous modification `Z` of the normalized chaos series and all `s < t`, `y`, `x`:
`E[(ρ(t − s, x − y) Z((s, y, t, x), β))²] ≤ ρ(t − s, x − y)² K(t − s)`, and the integrand
`1_{(s,t)}(r) ρ(t − r, x − z) ρ(r − s, z − y) Z((s, y, r, z), β)` (`0` for `r ≤ s`) has
`L²(ℙ ⊗ dr dz)` norm squared at most `ρ(t − s, x − y)² K(t − s)`. -/
theorem exists_field_secondMoment_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (β : ℝ) :
    ∃ K : ℝ → ℝ≥0∞, Monotone K ∧ (∀ u : ℝ, K u < ⊤) ∧
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ (s y t x : ℝ) (h : s < t),
        (∫⁻ ω, ENNReal.ofReal ((heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) ^ 2) ∂P
          ≤ ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * K (t - s)) ∧
        (∫⁻ q, ENNReal.ofReal (((Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.2.1 *
            heat (t - q.2.1) (x - q.2.2) *
            (if h' : s < q.2.1 then
              heat (q.2.1 - s) (q.2.2 - y) * Z q.1 (⟨(s, y, q.2.1, q.2.2), h'.le⟩, β)
            else 0)) ^ 2) ∂(P.prod (volume : Measure (ℝ × ℝ)))
          ≤ ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * K (t - s)) := by
  -- Recall the positive second moment from lem:mombd before choosing the field or points.
  obtain ⟨C₂, hC₂, hmoment⟩ := exists_chaos_sum_abs_moment_bound_uniform (2 : ℝ) (by norm_num)
  let K₁ : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (C₂ * Real.exp (C₂ * β ^ 4 * u))
  have hK₁m : Monotone K₁ := by
    intro u v huv
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv (by positivity))) hC₂.le)
  have hK₁f (u : ℝ) : K₁ u < ⊤ := ENNReal.ofReal_lt_top
  set c₀ : ℝ := ∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ ((0 : ℝ) - 1 / 2)
    with hc₀
  set C : ℝ≥0∞ := ENNReal.ofReal (c₀ / (2 * Real.sqrt Real.pi)) with hC
  refine ⟨fun u => (K₁ u + 1) * (1 + ENNReal.ofReal (Real.sqrt u) * C), ?_, ?_, ?_⟩
  · intro u v huv
    exact mul_le_mul' (add_le_add_left (hK₁m huv) 1) (add_le_add_right
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt huv)) C) 1)
  · intro u
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨hK₁f u, ENNReal.one_lt_top⟩)
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
  intro Z hZ s y t x hst
  have hZm : Measurable Z := hZ.1
  set f : ℝ → ℝ → ℝ≥0∞ := fun r z => ∫⁻ ω, ENNReal.ofReal ((if h : s < r then
      heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), h.le⟩, β) else 0) ^ 2) ∂P with hfdef
  have hfpt : ∀ (r z : ℝ) (hr : s < r), f r z = ∫⁻ ω, ENNReal.ofReal
      ((heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hr.le⟩, β)) ^ 2) ∂P := by
    intro r z hr
    simp only [hfdef, hr, ↓reduceDIte]
  have hton : ∀ r z : ℝ, ∫⁻ q, ENNReal.ofReal (((Set.Ioo s r).indicator (fun _ => (1 : ℝ)) q.2.1 *
        heat (r - q.2.1) (z - q.2.2) *
        (if h' : s < q.2.1 then
          heat (q.2.1 - s) (q.2.2 - y) * Z q.1 (⟨(s, y, q.2.1, q.2.2), h'.le⟩, β)
        else 0)) ^ 2) ∂(P.prod (volume : Measure (ℝ × ℝ))) =
      ∫⁻ r' in Set.Ioo s r, ∫⁻ z', ENNReal.ofReal (heat (r - r') (z - z') ^ 2) * f r' z' :=
    fun r z => lintegral_integrand_sq P Z hZm s y β r z
  have hf : ∀ (r z : ℝ), s < r →
      f r z ≤ ENNReal.ofReal (heat (r - s) (z - y) ^ 2) * (K₁ (r - s) + 1) := by
    intro r z hr
    obtain ⟨I, hI, hpt⟩ := hZ.2
    obtain ⟨V, hV, hrep⟩ := (hpt s y r z β hr.le).1 hr
    obtain ⟨V₀, hV₀, -⟩ := (hpt 0 0 (r - s) 0 β (sub_pos.2 hr).le).1 (sub_pos.2 hr)
    -- The shift and shear invariances of lem:cov identify this point with the root.
    have hroot := normalized_chaos_root_identDistrib P W I s y r z β V V₀ hW
      (fun k _ => hI k) hr hV (by simpa only [sub_zero] using hV₀)
    have hbound := hmoment Ω P W hW I hI 0 0 (r - s) 0 β V₀ (sub_pos.2 hr).le hV₀
    simp only [sub_zero] at hbound
    calc f r z
        = ENNReal.ofReal (heat (r - s) (z - y) ^ 2) *
            ∫⁻ ω, ENNReal.ofReal |1 + V ω| ^ (2 : ℝ) ∂P := by
          rw [hfpt r z hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr_ae (hrep.mono fun ω hω => ?_)
          dsimp only at hω ⊢
          rw [hω, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.rpow_two,
            ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      _ = ENNReal.ofReal (heat (r - s) (z - y) ^ 2) *
            ∫⁻ ω, ENNReal.ofReal |1 + V₀ ω| ^ (2 : ℝ) ∂P := by
          congr 1
          simpa only [Function.comp_apply] using
            (hroot.comp (by fun_prop : Measurable
              (fun a : ℝ => ENNReal.ofReal |a| ^ (2 : ℝ)))).lintegral_eq
      _ ≤ ENNReal.ofReal (heat (r - s) (z - y) ^ 2) * (K₁ (r - s) + 1) := by
          exact mul_le_mul' le_rfl (hbound.trans le_self_add)
  -- Tonelli and lem:int1 bound the superposition integrand using the same monotone K.
  refine ⟨?_, ?_⟩
  · rw [← hfpt t x hst]
    refine (hf t x hst).trans ?_
    gcongr
    exact le_mul_of_one_le_right' le_self_add
  · rw [hton t x]
    have hKt : K₁ (t - s) + 1 ≠ ⊤ := (ENNReal.add_lt_top.2 ⟨hK₁f _, ENNReal.one_lt_top⟩).ne
    calc ∫⁻ r in Set.Ioo s t, ∫⁻ z, ENNReal.ofReal (heat (t - r) (x - z) ^ 2) * f r z
        ≤ ∫⁻ r in Set.Ioo s t, ∫⁻ z, ENNReal.ofReal
            (heat (t - r) (x - z) ^ 2 * heat (r - s) (z - y) ^ 2 * (r - s) ^ (0 : ℝ)) *
              (K₁ (t - s) + 1) := by
          refine setLIntegral_mono' measurableSet_Ioo fun r hr => lintegral_mono fun z => ?_
          rw [Real.rpow_zero, mul_one, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
          gcongr
          refine (hf r z hr.1).trans ?_
          gcongr
          exact hK₁m (by linarith [hr.2])
      _ = (∫⁻ r in Set.Ioo s t, ∫⁻ z, ENNReal.ofReal
            (heat (t - r) (x - z) ^ 2 * heat (r - s) (z - y) ^ 2 * (r - s) ^ (0 : ℝ))) *
              (K₁ (t - s) + 1) := by
          rw [← lintegral_mul_const' _ _ hKt]
          refine lintegral_congr fun r => ?_
          rw [← lintegral_mul_const' _ _ hKt]
      _ = ENNReal.ofReal (heat (t - s) (x - y) ^ 2 * (t - s) ^ ((0 : ℝ) + 1 / 2) /
            (2 * Real.sqrt Real.pi) * c₀) * (K₁ (t - s) + 1) := by
          rw [(lintegral_heat_sq_mul_heat_sq_rpow s y t x 0 (by norm_num)).2]
      _ ≤ ENNReal.ofReal (heat (t - s) (x - y) ^ 2) *
            ((K₁ (t - s) + 1) * (1 + ENNReal.ofReal (Real.sqrt (t - s)) * C)) := by
          have e : heat (t - s) (x - y) ^ 2 * (t - s) ^ ((0 : ℝ) + 1 / 2) /
              (2 * Real.sqrt Real.pi) * c₀ =
              heat (t - s) (x - y) ^ 2 * Real.sqrt (t - s) * (c₀ / (2 * Real.sqrt Real.pi)) := by
            rw [zero_add, ← Real.sqrt_eq_rpow]
            ring
          rw [e, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)),
            ENNReal.ofReal_mul (sq_nonneg _), ← hC]
          calc ENNReal.ofReal (heat (t - s) (x - y) ^ 2) *
                ENNReal.ofReal (Real.sqrt (t - s)) * C * (K₁ (t - s) + 1)
              = ENNReal.ofReal (heat (t - s) (x - y) ^ 2) *
                ((K₁ (t - s) + 1) * (ENNReal.ofReal (Real.sqrt (t - s)) * C)) := by ring
            _ ≤ _ := by gcongr; exact le_add_self

private lemma l2_formula' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν = (∫⁻ q, ‖f q‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf

/-- The zero-temperature Walsh-domain step of `lem:uniq` (V5 (c)). For a white noise `W`, a Walsh integral `J` from `s` and an s-finite measure `μ` with
`∫ ρ(t − s, x − y) μ(dy) < ∞`, the integral `∫ ρ(r − s, z − y) μ(dy)` is finite for every
`(r, z)` with `s < r < t`, and the deterministic integrand
`(ω, (r, z)) ↦ 1_{(s,t)}(r) ρ(t − r, x − z) ∫ ρ(r − s, z − y) μ(dy)` is the class of an element
of the Walsh domain `𝒫₂`. -/
theorem exists_walshDomain_heat_mul_integral_heat {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W s G J) (μ : Measure ℝ) [SFinite μ] (t x : ℝ)
    (hμ : ∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y)) ∂μ < ⊤) :
    (∀ q : ℝ × ℝ, q.1 ∈ Set.Ioo s t →
      Integrable (fun y => heat (q.1 - s) (q.2 - y)) μ) ∧
    ∃ X : walshDomain P s G,
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
        fun p => (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 *
          heat (t - p.2.1) (x - p.2.2) * ∫ y, heat (p.2.1 - s) (p.2.2 - y) ∂μ := by
  by_cases hst : s < t
  swap
  · refine ⟨fun q hq => absurd (hq.1.trans hq.2) hst, 0, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))] with p hp
    have hp' : p.2.1 ∉ Set.Ioo s t := fun h => hst (h.1.trans h.2)
    rw [Submodule.coe_zero, hp, Set.indicator_of_notMem hp', zero_mul, zero_mul, Pi.zero_apply]
  -- The family `h y (r, z) = 1_{(s,t)}(r) ρ(t − r, x − z) ρ(r − s, z − y)`.
  set h : ℝ → ℝ × ℝ → ℝ := fun y q => (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
    heat (t - q.1) (x - q.2) * heat (q.1 - s) (q.2 - y) with hdef
  have hhm : Measurable (Function.uncurry h) :=
    (((Measurable.indicator measurable_const measurableSet_Ioo).comp
      (f := fun p : ℝ × (ℝ × ℝ) => p.2.1) (by fun_prop)).mul
      (measurable_heat.comp (f := fun p : ℝ × (ℝ × ℝ) => (t - p.2.1, x - p.2.2))
        (by fun_prop))).mul
      (measurable_heat.comp (f := fun p : ℝ × (ℝ × ℝ) => (p.2.1 - s, p.2.2 - p.1))
        (by fun_prop))
  set M : ℝ := (t - s) ^ ((0 : ℝ) + 1 / 2) / (2 * Real.sqrt Real.pi) *
    ∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ ((0 : ℝ) - 1 / 2) with hM
  -- The norm of each member (V2 at `γ = 0`).
  have hnorm : ∀ y : ℝ, ∫⁻ q, ‖h y q‖ₑ ^ 2 =
      ENNReal.ofReal (heat (t - s) (x - y)) ^ 2 * ENNReal.ofReal M := by
    intro y
    have hv := (lintegral_heat_sq_mul_heat_sq_rpow s y t x 0 (by norm_num)).2
    have e : heat (t - s) (x - y) ^ 2 * (t - s) ^ ((0 : ℝ) + 1 / 2) / (2 * Real.sqrt Real.pi) *
        ∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ ((0 : ℝ) - 1 / 2) =
        heat (t - s) (x - y) ^ 2 * M := by
      rw [hM]
      ring
    rw [e, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (HeatKernel.heat_nonneg _ _)] at hv
    rw [← hv]
    have hm : Measurable (fun q : ℝ × ℝ => ‖h y q‖ₑ ^ 2) :=
      (hhm.comp (f := fun q : ℝ × ℝ => (y, q)) (by fun_prop)).enorm.pow_const 2
    rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Set.Ioo s t
    · rw [Set.indicator_of_mem hr]
      refine lintegral_congr fun z => ?_
      simp only [hdef, Set.indicator_of_mem hr, one_mul, Real.rpow_zero, mul_one]
      rw [Real.enorm_of_nonneg (mul_nonneg (HeatKernel.heat_nonneg _ _) (HeatKernel.heat_nonneg _ _)),
        ← ENNReal.ofReal_pow (mul_nonneg (HeatKernel.heat_nonneg _ _) (HeatKernel.heat_nonneg _ _)), mul_pow]
    · rw [Set.indicator_of_notMem hr]
      refine (lintegral_congr fun z => ?_).trans lintegral_zero
      simp only [hdef, Set.indicator_of_notMem hr, zero_mul, enorm_zero]
      norm_num
  -- Minkowski's integral inequality (F1).
  have hA : ENNReal.ofReal M ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
  have hb : (∫⁻ q, (∫⁻ y, ‖h y q‖ₑ ∂μ) ^ 2) ^ (1 / 2 : ℝ) < ⊤ := by
    refine (rpow_lintegral_sq_lintegral_le μ volume (fun y q => ‖h y q‖ₑ) hhm.enorm).trans_lt ?_
    have e : ∀ y : ℝ, (∫⁻ q, ‖h y q‖ₑ ^ 2) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (heat (t - s) (x - y)) * ENNReal.ofReal M ^ (1 / 2 : ℝ) := by
      intro y
      rw [hnorm y, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      simpa using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide)
        (ENNReal.ofReal (heat (t - s) (x - y)))
    simp only [e]
    rw [lintegral_mul_const' _ _ hA]
    exact ENNReal.mul_lt_top hμ hA.lt_top
  refine ⟨fun q hq => ?_, ?_⟩
  · -- Integrability of the inner integral at every `(r, z)` with `s < r < t`: compare with
    -- `ρ(t − s, x − ·)`, which is `μ`-integrable by `hμ`.
    have hi : Integrable (fun y => heat (t - s) (x - y)) μ := by
      refine ⟨(measurable_heat.comp (f := fun y : ℝ => (t - s, x - y))
        (by fun_prop)).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 ?_⟩
      refine lt_of_eq_of_lt (lintegral_congr fun y => ?_) hμ
      rw [Real.enorm_of_nonneg (HeatKernel.heat_nonneg _ _)]
    refine (hi.const_mul ((Real.sqrt (2 * Real.pi * (q.1 - s)))⁻¹ *
        Real.sqrt (2 * Real.pi * (t - s)) *
        Real.exp ((x - q.2) ^ 2 / (2 * ((t - s) - (q.1 - s)))))).mono'
      (measurable_heat.comp (f := fun y : ℝ => (q.1 - s, q.2 - y))
        (by fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (HeatKernel.heat_nonneg _ _)]
    exact heat_le_const_mul_heat (sub_pos.2 hq.1) (by linarith [hq.2]) x q.2 y
  · -- The integrand is in `L²(dr dz)` and vanishes before `s`, so W7 (ii) applies.
    have hsm : StronglyMeasurable (fun q : ℝ × ℝ => ∫ y, h y q ∂μ) :=
      hhm.stronglyMeasurable.integral_prod_left (μ := μ)
    have hmem : MemLp (fun q : ℝ × ℝ => ∫ y, h y q ∂μ) 2 volume := by
      rw [memLp_iff, l2_formula' hsm.aestronglyMeasurable]
      exact (ENNReal.rpow_le_rpow (lintegral_mono fun q =>
        pow_le_pow_left₀ zero_le (enorm_integral_le_lintegral_enorm (fun y => h y q)) 2)
        (by norm_num)).trans_lt hb
    have hh0 : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), q.1 ≤ s →
        (hmem.toLp (fun q : ℝ × ℝ => ∫ y, h y q ∂μ) : ℝ × ℝ → ℝ) q = 0 := by
      filter_upwards [hmem.coeFn_toLp] with q hq hqs
      have hqI : q.1 ∉ Set.Ioo s t := fun h' => (not_lt.2 hqs) h'.1
      rw [hq]
      simp only [hdef, Set.indicator_of_notMem hqI, zero_mul, integral_zero]
    obtain ⟨X, hX, -⟩ := exists_walshDomain_ae_eq_and_walsh_ae_eq_noise P W hW s G J hJ
      (hmem.toLp (fun q : ℝ × ℝ => ∫ y, h y q ∂μ)) hh0
    refine ⟨X, ?_⟩
    filter_upwards [hX, Measure.quasiMeasurePreserving_snd.ae hmem.coeFn_toLp] with p h1 h2
    rw [h1, h2]
    simp only [hdef]
    rw [integral_const_mul]

end GreensCDRP

end
