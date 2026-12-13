module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Noise.RestartCompatible
import GreensCDRP.Setting.Provider.RnFieldMildGreen
import GreensCDRP.Walsh.RestartLocality
import GreensCDRP.Walsh.Defs
import GreensCDRP.InitialConditions.HeatConvolution
import GreensCDRP.MeasureTheory.FiniteWeightedFubini
import GreensCDRP.Mild.SecondMoment
import GreensCDRP.Mild.FieldMeasurable
import GreensCDRP.MildSolutions.RestartDatum
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.GaussianAdapters.HeatKernel

/-! The hard restarted mild equation, derived from A4(a), F2/V5 and H32.
Its assertion is a conclusion, never a source-facing hypothesis. -/
@[expose] public section
namespace GreensCDRP
open MeasureTheory
universe u

open Filter in
private theorem continuous_field_rm (zf : C(↥timeOrderedQuadruples × ℝ, ℝ)) {α : Type*}
    [TopologicalSpace α] (g : α → ℝ × ℝ × ℝ × ℝ) (hg : Continuous g)
    (hmem : ∀ a, g a ∈ timeOrderedQuadruples) (β : ℝ) :
    Continuous (fun a => zf (⟨g a, hmem a⟩, β)) :=
  zf.continuous.comp ((hg.subtype_mk hmem).prodMk continuous_const)

open Filter in
/-- `z ↦ ρ(u, x − z) g(z)` is integrable when `g ≥ 0` is continuous and `g(z) dz ∈ ICM`. -/
private theorem integrable_heat_mul_of_icm_rm {g : ℝ → ℝ} (hgc : Continuous g)
    (hg0 : ∀ z, 0 ≤ g z)
    (hicm : (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (g z)) ∈ icm)
    {u : ℝ} (hu : 0 < u) (x : ℝ) : Integrable (fun z => heat u (x - z) * g z) := by
  have hi := HeatKernel.integrable_heat_of_mem_icm hicm hu x
  rw [integrable_withDensity_iff_integrable_smul' hgc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  refine hi.congr (Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hg0 z)]
  ring

open Filter in
/-- `‖a‖ₑ² = ofReal (a²)`. -/
private theorem enorm_sq_rm (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]

open Filter in
/-- `(ofReal (a²))^{1/2} = ofReal a` for `a ≥ 0`. -/
private theorem ofReal_sq_rpow_half_rm {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (a ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal a := by
  rw [ENNReal.ofReal_pow ha, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

open Filter in
/-- The fixed-time boundary `{time = r}` is a null set of `ℙ ⊗ dr dz`. -/
private theorem ae_time_ne_rm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℝ) :
    ∀ᵐ q ∂(P.prod (volume : Measure (ℝ × ℝ))), q.2.1 ≠ r := by
  rw [ae_iff]
  have he : {q : Ω × (ℝ × ℝ) | ¬q.2.1 ≠ r} = Set.univ ×ˢ ({r} ×ˢ Set.univ) := by
    ext q
    simp
  rw [he, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton,
    zero_mul, mul_zero]

open Filter in
/-- The lower part of the Walsh integral, by stochastic Fubini (F2) with V5 and the heat
Chapman–Kolmogorov identity: the integrand `1_{(s,r)}(v) ρ(t − v, x − w) U(v,w)` lies in the
Walsh domain from `s` and its integral is `(∫ ρ(t − r, x − z) U(r,z) dz − ρ(t − s, x − y))/β`. -/
private theorem exists_lower_part_rm (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z)
    (s r y β : ℝ) (hsr : s < r) (hβ : β ≠ 0) (U : ℝ → ℝ → Ω → ℝ)
    (hU : ∀ (t : ℝ) (hst : s < t) (x : ℝ) (ω : Ω),
      U t x ω = heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), hst.le⟩, β))
    (J : walshDomain P s (noiseFiltration P W s) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hint : ∀ (t : ℝ), s < t → ∀ x : ℝ, ∃ X : walshDomain P s (noiseFiltration P W s),
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
        (fun p => (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 *
          heat (t - p.2.1) (x - p.2.2) * U p.2.1 p.2.2 p.1) ∧
      U t x =ᵐ[P] fun ω => heat (t - s) (x - y) + β * (J X : Ω → ℝ) ω)
    (hI : ∀ᵐ ω ∂P, ∀ (t : ℝ), r < t → ∀ x : ℝ,
      Integrable (fun z : ℝ => heat (t - r) (x - z) * U r z ω))
    (t x : ℝ) (hrt : r < t) :
    ∃ XF : walshDomain P s (noiseFiltration P W s),
      ((XF : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
        (fun p => (Set.Ioo s r).indicator (fun _ => (1 : ℝ)) p.2.1 *
          heat (t - p.2.1) (x - p.2.2) * U p.2.1 p.2.2 p.1) ∧
      (J XF : Ω → ℝ) =ᵐ[P] fun ω =>
        ((∫ z : ℝ, heat (t - r) (x - z) * U r z ω) - heat (t - s) (x - y)) / β := by
  obtain ⟨K, -, hKfin, hK⟩ := exists_field_secondMoment_bound P W hW β
  -- The field from `(s, y)`, extended by `0` before `s`, in the form of V5.
  let D : Ω × (ℝ × ℝ) → ℝ := fun q => if h : s < q.2.1 then
    heat (q.2.1 - s) (q.2.2 - y) * Z q.1 (⟨(s, y, q.2.1, q.2.2), h.le⟩, β) else 0
  have hD : Measurable D := by
    have e : D = fun q => heat (q.2.1 - s) (q.2.2 - y) *
        (if h : s < q.2.1 then Z q.1 (⟨(s, y, q.2.1, q.2.2), h.le⟩, β) else 0) := by
      funext q
      by_cases h : s < q.2.1
      · simp only [D, h, ↓reduceDIte]
      · simp only [D, h, ↓reduceDIte, mul_zero]
    rw [e]
    exact (measurable_heat.comp (f := fun q : Ω × (ℝ × ℝ) => (q.2.1 - s, q.2.2 - y))
      (by fun_prop)).mul (measurable_field_dite Z hZ.1 s y β)
  -- The family over the intermediate point `z` and its Walsh integrals.
  let F : ℝ → Ω × (ℝ × ℝ) → ℝ := fun z q => heat (t - r) (x - z) *
    ((Set.Ioo s r).indicator (fun _ => (1 : ℝ)) q.2.1 * heat (r - q.2.1) (z - q.2.2) * D q)
  let Ψ : ℝ → Ω → ℝ := fun z ω => heat (t - r) (x - z) *
    ((heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hsr.le⟩, β) - heat (r - s) (z - y)) / β)
  have hF : Measurable (Function.uncurry F) :=
    (measurable_heat.comp (f := fun p : ℝ × (Ω × (ℝ × ℝ)) => (t - r, x - p.1))
      (by fun_prop)).mul
      ((((Measurable.indicator measurable_const measurableSet_Ioo).comp
        (f := fun p : ℝ × (Ω × (ℝ × ℝ)) => p.2.2.1) (by fun_prop)).mul
        (measurable_heat.comp (f := fun p : ℝ × (Ω × (ℝ × ℝ)) => (r - p.2.2.1, p.1 - p.2.2.2))
          (by fun_prop))).mul (hD.comp measurable_snd))
  have hΨ : Measurable (Function.uncurry Ψ) := by
    have hp : Measurable (fun p : ℝ × Ω => ((⟨(s, y, r, p.1), hsr.le⟩ : ↥timeOrderedQuadruples), β)) := by
      refine Measurable.prodMk (Measurable.subtype_mk ?_) measurable_const
      fun_prop
    have hZp := (measurable_continuousMap_orderedQuad_eval Z hZ.1).comp
      (f := fun p : ℝ × Ω => (p.2, ((⟨(s, y, r, p.1), hsr.le⟩ : ↥timeOrderedQuadruples), β)))
      (measurable_snd.prodMk hp)
    have hh1 := measurable_heat.comp (f := fun p : ℝ × Ω => (t - r, x - p.1)) (by fun_prop)
    have hh2 := measurable_heat.comp (f := fun p : ℝ × Ω => (r - s, p.1 - y)) (by fun_prop)
    exact hh1.mul (((hh2.mul hZp).sub hh2).div_const β)
  have hFD : ∀ᵐ z ∂(volume : Measure ℝ), ∃ X : walshDomain P s (noiseFiltration P W s),
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] F z ∧ (J X : Ω → ℝ) =ᵐ[P] Ψ z := by
    refine Eventually.of_forall fun z => ?_
    obtain ⟨Xz, hXz, hUz⟩ := hint r hsr z
    refine ⟨heat (t - r) (x - z) • Xz, ?_, ?_⟩
    · have hc : ((heat (t - r) (x - z) • Xz : walshDomain P s (noiseFiltration P W s)) :
          Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) =
          heat (t - r) (x - z) • (Xz : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) := rfl
      rw [hc]
      filter_upwards [Lp.coeFn_smul (heat (t - r) (x - z))
        (Xz : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))), hXz] with q h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      simp only [F]
      congr 1
      by_cases hv : s < q.2.1
      · simp only [D, hv, ↓reduceDIte, hU q.2.1 hv q.2.2 q.1]
      · rw [Set.indicator_of_notMem (fun h => hv h.1), zero_mul, zero_mul, zero_mul]
    · rw [map_smul]
      filter_upwards [Lp.coeFn_smul (heat (t - r) (x - z)) (J Xz), hUz] with ω h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul]
      simp only [Ψ]
      rw [hU r hsr z ω] at h2
      congr 1
      field_simp
      linarith
  -- D4, lem:ChaKol (1137): use a finite product-of-heat-kernels outer measure.
  have hbd : ∀ z : ℝ,
      (∫⁻ q, ‖F z q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ)))) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (heat (t - r) (x - z) * heat (r - s) (z - y)) *
          K (r - s) ^ (1 / 2 : ℝ) := by
    intro z
    have h5 := (hK Z hZ s y r z hsr).2
    have heq : ∫⁻ q, ‖F z q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ))) =
        ENNReal.ofReal (heat (t - r) (x - z) ^ 2) *
          ∫⁻ q, ENNReal.ofReal (((Set.Ioo s r).indicator (fun _ => (1 : ℝ)) q.2.1 *
            heat (r - q.2.1) (z - q.2.2) * D q) ^ 2)
            ∂(P.prod (volume : Measure (ℝ × ℝ))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun q => ?_
      simp only [F]
      rw [enorm_sq_rm, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [heq]
    calc (ENNReal.ofReal (heat (t - r) (x - z) ^ 2) *
          ∫⁻ q, ENNReal.ofReal (((Set.Ioo s r).indicator (fun _ => (1 : ℝ)) q.2.1 *
            heat (r - q.2.1) (z - q.2.2) * D q) ^ 2)
            ∂(P.prod (volume : Measure (ℝ × ℝ)))) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (heat (t - r) (x - z) ^ 2) *
            (ENNReal.ofReal (heat (r - s) (z - y) ^ 2) * K (r - s))) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ofReal_sq_rpow_half_rm (HeatKernel.heat_nonneg _ _),
            ofReal_sq_rpow_half_rm (HeatKernel.heat_nonneg _ _),
            ENNReal.ofReal_mul (HeatKernel.heat_nonneg _ _), mul_assoc]
  have hw : Measurable (fun z => heat (t - r) (x - z) * heat (r - s) (z - y)) :=
    (measurable_heat.comp (f := fun z : ℝ => (t - r, x - z)) (by fun_prop)).mul
      (measurable_heat.comp (f := fun z : ℝ => (r - s, z - y)) (by fun_prop))
  have hp (u v : ℝ) (hu : 0 < u) : 0 < heat u v := by
    delta heat
    rw [Set.indicator_of_mem (Set.mem_Ioi.2 hu), mul_one]
    exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) (Real.exp_pos _)
  have hwpos (z : ℝ) : 0 < heat (t - r) (x - z) * heat (r - s) (z - y) :=
    mul_pos (hp _ _ (sub_pos.2 hrt)) (hp _ _ (sub_pos.2 hsr))
  have hhh := integral_heat_mul_heat (t - r) (r - s) (sub_pos.2 hrt) (sub_pos.2 hsr) x y
  have hwlt : ∫⁻ z, ENNReal.ofReal (heat (t - r) (x - z) * heat (r - s) (z - y)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hhh.1
      (Eventually.of_forall fun z => (hwpos z).le)]
    exact ENNReal.ofReal_lt_top
  obtain ⟨-, -, XF, hXF, hJXF⟩ := exists_integral_mem_of_isometry_of_weight P
    (walshDomain P s (noiseFiltration P W s)) (isClosed_walshDomain P s _) J volume
    (fun z => heat (t - r) (x - z) * heat (r - s) (z - y)) hw hwpos hwlt
    F hF Ψ hΨ hFD _ (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hKfin _).ne)
    (Eventually.of_forall hbd)
  -- `∫ F z q dz` by the heat Chapman–Kolmogorov identity.
  have hFint : ∀ q : Ω × (ℝ × ℝ), ∫ z, F z q =
      (Set.Ioo s r).indicator (fun _ => (1 : ℝ)) q.2.1 * heat (t - q.2.1) (x - q.2.2) * D q := by
    intro q
    by_cases hv : q.2.1 ∈ Set.Ioo s r
    · have e : ∀ z, F z q = D q * (heat (t - r) (x - z) * heat (r - q.2.1) (z - q.2.2)) := by
        intro z
        simp only [F, Set.indicator_of_mem hv]
        ring
      simp_rw [e]
      rw [integral_const_mul, (integral_heat_mul_heat (t - r) (r - q.2.1) (sub_pos.2 hrt)
        (sub_pos.2 hv.2) x q.2.2).2, Set.indicator_of_mem hv,
        show t - r + (r - q.2.1) = t - q.2.1 by ring]
      ring
    · simp only [F, Set.indicator_of_notMem hv, zero_mul, mul_zero, integral_zero]
  refine ⟨XF, ?_, ?_⟩
  · filter_upwards [hXF] with q hq
    rw [hq, hFint q]
    by_cases hv : s < q.2.1
    · simp only [D, hv, ↓reduceDIte, hU q.2.1 hv q.2.2 q.1]
    · rw [Set.indicator_of_notMem (fun h => hv h.1), zero_mul, zero_mul, zero_mul]
  · filter_upwards [hJXF, hI] with ω h1 h2
    rw [h1]
    have e : ∀ z, Ψ z ω = (heat (t - r) (x - z) * U r z ω -
        heat (t - r) (x - z) * heat (r - s) (z - y)) / β := by
      intro z
      simp only [Ψ]
      rw [hU r hsr z ω]
      ring
    simp_rw [e]
    have hhh := integral_heat_mul_heat (t - r) (r - s) (sub_pos.2 hrt) (sub_pos.2 hsr) x y
    rw [integral_div, integral_sub (h2 t hrt x) hhh.1, hhh.2,
      show t - r + (r - s) = t - s by ring]

open Filter in
/-- The Green function solves the restarted mild equation in `lem:ChaKol`, using the
finite weighted stochastic interchange of amended D4 for its lower integral. -/
theorem isMildSolution_green_restart
    (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z)
    (s r y β : ℝ) (hsr : s < r) (hβ : β ≠ 0)
    (U : ℝ → ℝ → Ω → ℝ)
    (hU : ∀ (t : ℝ) (hst : s < t) (x : ℝ) (ω : Ω),
      U t x ω = heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), hst.le⟩, β)) :
    (∀ᵐ ω ∂P, ∀ (t : ℝ), r < t → ∀ x : ℝ,
      Integrable (fun z : ℝ => heat (t - r) (x - z) * U r z ω)) ∧
    IsMildSolution P W r
      (fun t ht => noiseFiltration P W s t (hsr.le.trans ht)) β
      (fun t x ω => ∫ z : ℝ, heat (t - r) (x - z) * U r z ω) U := by
  -- A4 (a): the field from `(s, y)` is a mild solution from `s`.
  obtain ⟨hmeas, hadapt, J, hJ, hint⟩ :=
    (GreensCDRP.Provider.greenFunction_mild_characterization Ω P W hW Z hZ s y β hβ).1 U hU
  -- The restarted datum `f(z) = U(r, z)` is in ICM almost surely (H23).
  let f : Ω → C(ℝ, ℝ) := fun ω =>
    ⟨fun z => heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hsr.le⟩, β),
      ((HeatKernel.continuous_heat_space _).comp (continuous_id.sub continuous_const)).mul
        (continuous_field_rm (Z ω) (fun z : ℝ => (s, y, r, z)) (by fun_prop)
          (fun _ => hsr.le) β)⟩
  obtain ⟨-, hfpos, hficm, -⟩ :=
    isRnField_restart_datum Ω P W hW Z hZ s r y β hsr f (fun _ _ => rfl)
  have hI : ∀ᵐ ω ∂P, ∀ (t : ℝ), r < t → ∀ x : ℝ,
      Integrable (fun z : ℝ => heat (t - r) (x - z) * U r z ω) := by
    filter_upwards [hfpos, hficm] with ω h0 hω t hrt x
    exact (integrable_heat_mul_of_icm_rm (f ω).continuous h0 hω (sub_pos.2 hrt) x).congr
      (Eventually.of_forall fun z => by
        simp only [hU r hsr z ω]
        rfl)
  refine ⟨hI, ?_, fun t hrt x => hadapt t (hsr.trans hrt) x, ?_⟩
  · -- Joint measurability on `Ω × (r, ∞) × ℝ`, by restriction from `Ω × (s, ∞) × ℝ`.
    have hι : Measurable (fun q : Ω × Set.Ioi r × ℝ =>
        (q.1, (⟨(q.2.1 : ℝ), hsr.trans q.2.1.2⟩ : Set.Ioi s), q.2.2)) :=
      measurable_fst.prodMk
        (((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).subtype_mk).prodMk
          (measurable_snd.comp measurable_snd))
    exact hmeas.comp hι
  · -- The Walsh integral from `r` for the restarted filtration (H32).
    obtain ⟨Jr, hJr, hJJr⟩ := exists_isWalshIntegral_restart_eq Ω P W s r hsr.le J hJ
    refine ⟨Jr, hJr, fun t hrt x => ?_⟩
    obtain ⟨Xs, hXs, hUeq⟩ := hint t (hsr.trans hrt) x
    obtain ⟨Y, hY⟩ := exists_walshDomain_restart_cut Ω P W s r hsr.le Xs
    have hle := walshDomain_noiseFiltration_restart_le Ω P W s r hsr.le
    let X' : walshDomain P s (noiseFiltration P W s) :=
      ⟨(Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))), hle Y.2⟩
    have hJX' : J X' = Jr Y := hJJr X' Y rfl
    obtain ⟨XF, hXF, hJXF⟩ := exists_lower_part_rm Ω P W hW Z hZ s r y β hsr hβ U hU J hint hI
      t x hrt
    have hnull := ae_time_ne_rm P r
    -- The lower part is `X_s` minus its cut.
    have hXeq : XF = Xs - X' := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [hXF, hXs, hY, Lp.coeFn_sub (Xs : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
        (X' : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))), hnull] with q h1 h2 h3 h4 h5
      rw [Submodule.coe_sub, h4, Pi.sub_apply, h1, h2]
      have h3' : ((X' : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) q =
          (Set.Ioi r).indicator (fun _ => (1 : ℝ)) q.2.1 *
            ((Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.2.1 * heat (t - q.2.1) (x - q.2.2) *
              U q.2.1 q.2.2 q.1) := by
        rw [← h2]
        exact h3
      rw [h3']
      rcases lt_or_gt_of_ne h5 with hv | hv
      · by_cases hs : s < q.2.1
        · rw [Set.indicator_of_mem (show q.2.1 ∈ Set.Ioo s r by exact ⟨hs, hv⟩),
            Set.indicator_of_mem (show q.2.1 ∈ Set.Ioo s t by exact ⟨hs, hv.trans hrt⟩),
            Set.indicator_of_notMem (show q.2.1 ∉ Set.Ioi r by exact not_lt.2 hv.le)]
          ring
        · rw [Set.indicator_of_notMem (show q.2.1 ∉ Set.Ioo s r by exact fun h => hs h.1),
            Set.indicator_of_notMem (show q.2.1 ∉ Set.Ioo s t by exact fun h => hs h.1)]
          ring
      · rw [Set.indicator_of_notMem (show q.2.1 ∉ Set.Ioo s r by exact fun h => lt_asymm hv h.2),
          Set.indicator_of_mem (show q.2.1 ∈ Set.Ioi r by exact hv)]
        ring
    have hJs : J Xs = J XF + Jr Y := by
      rw [hXeq, map_sub, hJX', sub_add_cancel]
    refine ⟨Y, ?_, ?_⟩
    · filter_upwards [hY, hXs] with q h1 h2
      rw [h1, h2]
      by_cases hv : r < q.2.1
      · rw [Set.indicator_of_mem (show q.2.1 ∈ Set.Ioi r by exact hv)]
        by_cases hvt : q.2.1 < t
        · rw [Set.indicator_of_mem (show q.2.1 ∈ Set.Ioo s t by exact ⟨hsr.trans hv, hvt⟩),
            Set.indicator_of_mem (show q.2.1 ∈ Set.Ioo r t by exact ⟨hv, hvt⟩)]
          ring
        · rw [Set.indicator_of_notMem (show q.2.1 ∉ Set.Ioo s t by exact fun h => hvt h.2),
            Set.indicator_of_notMem (show q.2.1 ∉ Set.Ioo r t by exact fun h => hvt h.2)]
          ring
      · rw [Set.indicator_of_notMem (show q.2.1 ∉ Set.Ioi r by exact hv),
          Set.indicator_of_notMem (show q.2.1 ∉ Set.Ioo r t by exact fun h => hv h.1)]
        ring
    · filter_upwards [hUeq, hJXF, Lp.coeFn_add (J XF) (Jr Y)] with ω h1 h2 h3
      rw [h1, hJs, h3, Pi.add_apply, h2]
      field_simp
      ring

end GreensCDRP
end
