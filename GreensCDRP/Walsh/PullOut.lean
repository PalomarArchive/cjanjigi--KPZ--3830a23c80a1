module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
import GreensCDRP.Walsh.Defs
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# F3: pulling a `G_s`-measurable factor through the Walsh integral

Interface of helper item F3 (Run 035 plan, revision 2.1, §4.5, row F3; correctness re-check,
§1). Let `G` be compatible with `W` from `s`, `J` a Walsh integral for `G`, `X ∈ 𝒫₂` and `ξ` a
`G_s`-measurable random variable such that `ξ X ∈ L²(ℙ ⊗ dr dz)`. Then `ξ X ∈ 𝒫₂` and
`J(ξ X) = ξ J(X)` almost surely.

Route: for bounded `ξ`, multiplication by `ξ` is continuous on `L²(ℙ ⊗ dr dz)` and on `L²(ℙ)`,
maps each elementary integrand `Y 1_{(a,b] × B}` to the elementary integrand `(ξ Y) 1_{(a,b] × B}`
(`ξ Y` is `G_a`-measurable, since `G_s ≤ G_a`), and commutes with `J` there; so it maps `𝒫₂`
into itself and commutes with `J` on `𝒫₂` by density. For general `ξ`, the truncations
`ξ 1_{|ξ| ≤ n}` give `ξ_n X → ξ X` in `L²` by dominated convergence, so `ξ X ∈ 𝒫₂` (closed) and
`J(ξ_n X) → J(ξ X)` in `L²(ℙ)`; along a subsequence the convergence is almost sure, while
`J(ξ_n X) = ξ_n J(X) → ξ J(X)` pointwise. Only clauses (i) and (ii) of compatibility are used.
-/

public section

namespace GreensCDRP

open MeasureTheory Filter Topology

/-- Multiplication by a bounded measurable function is a continuous linear map on `L²`. -/
private lemma exists_mul_continuousLinearMap {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ a, |g a| ≤ C) :
    ∃ M : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ f : Lp ℝ 2 μ, (M f : α → ℝ) =ᵐ[μ] fun a => g a * f a := by
  have hgm : MemLp g ⊤ μ := memLp_top_of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hC a)
  refine ⟨(ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2 (hgm.toLp g), fun f => ?_⟩
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hgm.toLp g) f,
    hgm.coeFn_toLp] with a h1 h2
  rw [ContinuousLinearMap.holderL_apply_apply, h1, ContinuousLinearMap.mul_apply', h2]

/-- `∫ ‖f‖² = ‖f‖₂²` in `ℝ≥0∞`. -/
private lemma lintegral_enorm_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  norm_num only [ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_ofNat]
  simpa only [Nat.cast_ofNat, one_div] using
    (ENNReal.rpow_inv_natCast_pow (by decide : (2 : ℕ) ≠ 0) (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ)).symm

/-- F3 for a bounded factor. -/
private lemma exists_walshDomain_mul_of_bounded {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ : IsWalshIntegral P W s G J) (ξ : Ω → ℝ)
    (hξ : Measurable[G s le_rfl] ξ) (C : ℝ) (hC : ∀ ω, |ξ ω| ≤ C) (X : walshDomain P s G) :
    ∃ X' : walshDomain P s G,
      ((X' : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
        (fun q => ξ q.1 * ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
          Ω × (ℝ × ℝ) → ℝ) q) ∧
      (J X' : Ω → ℝ) =ᵐ[P] fun ω => ξ ω * (J X : Ω → ℝ) ω := by
  have hξm : Measurable ξ := hξ.mono (hG.1 s le_rfl) le_rfl
  obtain ⟨M₂, hM₂⟩ := exists_mul_continuousLinearMap (P.prod (volume : Measure (ℝ × ℝ)))
    (fun q : Ω × (ℝ × ℝ) => ξ q.1) (hξm.comp (f := fun q : Ω × (ℝ × ℝ) => q.1) measurable_fst)
    C (fun q => hC q.1)
  obtain ⟨M₁, hM₁⟩ := exists_mul_continuousLinearMap P ξ hξm C hC
  -- Multiplication by `ξ` on an elementary integrand.
  have hgen : ∀ e ∈ walshElementaryIntegrands P s G 2, M₂ e ∈ walshDomain P s G ∧
      ∀ (h₁ : M₂ e ∈ walshDomain P s G) (h₂ : e ∈ walshDomain P s G),
        J ⟨M₂ e, h₁⟩ = M₁ (J ⟨e, h₂⟩) := by
    intro e he
    obtain ⟨a, b, has, B, Y, hab, hB, hBf, hYG, hY, hX⟩ := he
    have hR : MeasurableSet (Set.Ioc a b ×ˢ B) := measurableSet_Ioc.prod hB
    have hRf := volume_Ioc_prod_ne_top a b hBf
    have hξa : Measurable[G a has] ξ := hξ.mono (hG.2.1 s a le_rfl has) le_rfl
    have hξY : Measurable[G a has] fun ω => ξ ω * Y ω := hξa.mul hYG
    have hξY2 : MemLp (fun ω => ξ ω * Y ω) 2 P :=
      hY.of_le_mul (hξm.aestronglyMeasurable.mul hY.aestronglyMeasurable)
        (Eventually.of_forall fun ω => by
          rw [norm_mul, Real.norm_eq_abs (ξ ω)]
          exact mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _))
    have hrep : ((M₂ e : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
          fun z => (fun ω => ξ ω * Y ω) z.1 *
            (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) z.2 := by
      filter_upwards [hM₂ e, hX] with z h1 h2
      rw [h1, h2]
      ring
    refine ⟨mem_walshDomain_of_ae_eq P s G (M₂ e) a b has B (fun ω => ξ ω * Y ω) hR hRf hab
      hξY hξY2 hrep, fun h₁ h₂ => ?_⟩
    refine Lp.ext ?_
    filter_upwards [hJ ⟨M₂ e, h₁⟩ a b has B (fun ω => ξ ω * Y ω) hR hRf hab hξY hξY2 hrep,
      hJ ⟨e, h₂⟩ a b has B Y hR hRf hab hYG hY hX, hM₁ (J ⟨e, h₂⟩)] with ω h1 h2 h3
    rw [h1, h3, h2]
    ring
  -- Multiplication by `ξ` maps the Walsh domain into itself.
  have hmaps : ∀ Z ∈ walshDomain P s G, M₂ Z ∈ walshDomain P s G := by
    have hle : walshDomain P s G ≤
        (walshDomain P s G).comap (M₂ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))) →ₗ[ℝ]
          Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :=
      walshDomain_le_of_isClosed P s G _ ((isClosed_walshDomain P s G).preimage M₂.continuous)
        (fun e he => (hgen e he).1)
    exact fun Z hZ => hle hZ
  -- The two continuous linear maps `X ↦ J(ξ X)` and `X ↦ ξ J(X)` agree on the Walsh domain.
  let T : walshDomain P s G →L[ℝ] walshDomain P s G :=
    (M₂.comp (walshDomain P s G).subtypeL).codRestrict (walshDomain P s G)
      (fun Z => hmaps Z Z.2)
  let L₁ : walshDomain P s G →L[ℝ] Lp ℝ 2 P := J.toContinuousLinearMap.comp T
  let L₂ : walshDomain P s G →L[ℝ] Lp ℝ 2 P := M₁.comp J.toContinuousLinearMap
  have hspan := span_walshElementarySet_le_walshDomain P s G
  have hcomp : (L₁ : walshDomain P s G →ₗ[ℝ] Lp ℝ 2 P) ∘ₗ Submodule.inclusion hspan =
      (L₂ : walshDomain P s G →ₗ[ℝ] Lp ℝ 2 P) ∘ₗ Submodule.inclusion hspan := by
    refine LinearMap.ext_on Submodule.span_span_coe_preimage ?_
    rintro e (he : (e : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) ∈
      walshElementaryIntegrands P s G 2)
    exact (hgen e he).2 _ _
  have hL : L₁ = L₂ := ContinuousLinearMap.ext (congrFun
    ((denseRange_inclusion_walshDomain P s G).equalizer L₁.continuous L₂.continuous
      (funext fun c => LinearMap.congr_fun hcomp c)))
  refine ⟨T X, hM₂ X, ?_⟩
  have hTX : J (T X) = M₁ (J X) := ContinuousLinearMap.ext_iff.1 hL X
  rw [hTX]
  exact hM₁ (J X)

/-- From `∫ ‖gₙ‖² → 0` to `‖gₙ‖₂ → 0`. -/
private lemma tendsto_eLpNorm_two_of_tendsto_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : ℕ → α → ℝ} (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (h : Tendsto (fun n => ∫⁻ a, ‖g n a‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (g n) 2 μ) atTop (𝓝 0) := by
  have heq : ∀ n, eLpNorm (g n) 2 μ = (∫⁻ a, ‖g n a‖ₑ ^ 2 ∂μ) ^ ((2 : ℕ)⁻¹ : ℝ) := by
    intro n
    rw [lintegral_enorm_sq_eq_eLpNorm_sq μ (hg n),
      ENNReal.pow_rpow_inv_natCast (by norm_num : (2 : ℕ) ≠ 0)]
  simp_rw [heq]
  have h0 : (0 : ENNReal) = (0 : ENNReal) ^ ((2 : ℕ)⁻¹ : ℝ) :=
    (ENNReal.zero_rpow_of_pos (by norm_num)).symm
  rw [h0]
  exact (ENNReal.continuous_rpow_const.tendsto _).comp h

/-- F3. Pull-out of a `G_s`-measurable factor: if `X ∈ 𝒫₂`, `ξ` is `G_s`-measurable and
`ξ X ∈ L²(ℙ ⊗ dr dz)`, then `ξ X` is (the class of) an element `X'` of `𝒫₂` and
`J(X') = ξ J(X)` almost surely. -/
theorem exists_walshDomain_mul_of_measurable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ : IsWalshIntegral P W s G J) (ξ : Ω → ℝ)
    (hξ : Measurable[G s le_rfl] ξ) (X : walshDomain P s G)
    (hξX : MemLp (fun q : Ω × (ℝ × ℝ) =>
      ξ q.1 * ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) q) 2
      (P.prod (volume : Measure (ℝ × ℝ)))) :
    ∃ X' : walshDomain P s G,
      ((X' : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
        (fun q => ξ q.1 * ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
          Ω × (ℝ × ℝ) → ℝ) q) ∧
      (J X' : Ω → ℝ) =ᵐ[P] fun ω => ξ ω * (J X : Ω → ℝ) ω := by
  have hξm : Measurable ξ := hξ.mono (hG.1 s le_rfl) le_rfl
  -- Truncations `ξₙ = ξ 1_{|ξ| ≤ n}`.
  let ξn : ℕ → Ω → ℝ := fun n => (ξ ⁻¹' Set.Icc (-(n : ℝ)) n).indicator ξ
  have hξn : ∀ n, Measurable[G s le_rfl] (ξn n) := fun n => hξ.indicator (hξ measurableSet_Icc)
  have hξn_le : ∀ n ω, |ξn n ω| ≤ n := by
    intro n ω
    by_cases h : ω ∈ ξ ⁻¹' Set.Icc (-(n : ℝ)) n
    · simp only [ξn, Set.indicator_of_mem h]
      exact abs_le.2 h
    · simp only [ξn, Set.indicator_of_notMem h, abs_zero]
      exact Nat.cast_nonneg n
  have hξn_sub : ∀ n ω, |ξn n ω - ξ ω| ≤ |ξ ω| := by
    intro n ω
    by_cases h : ω ∈ ξ ⁻¹' Set.Icc (-(n : ℝ)) n
    · simp only [ξn, Set.indicator_of_mem h, sub_self, abs_zero]
      exact abs_nonneg _
    · simp only [ξn, Set.indicator_of_notMem h, zero_sub, abs_neg, le_refl]
  have hξn_ev : ∀ ω, ∀ᶠ n in atTop, ξn n ω = ξ ω := by
    intro ω
    filter_upwards [eventually_ge_atTop (Nat.ceil |ξ ω|)] with n hn
    have h : |ξ ω| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
    have hmem : ω ∈ ξ ⁻¹' Set.Icc (-(n : ℝ)) n := abs_le.1 h
    simp only [ξn, Set.indicator_of_mem hmem]
  choose Xn hXn hJXn using fun n =>
    exists_walshDomain_mul_of_bounded P W s G hG J hJ (ξn n) (hξn n) n (hξn_le n) X
  -- `ξₙ X → ξ X` in `L²(ℙ ⊗ dr dz)`, by dominated convergence.
  have hXm : Measurable ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have hlim : Tendsto (fun n => (Xn n : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) atTop
      (𝓝 (hξX.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm]
    let g : ℕ → Ω × (ℝ × ℝ) → ℝ := fun n q =>
      (ξn n q.1 - ξ q.1) * ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
        Ω × (ℝ × ℝ) → ℝ) q
    have hgm : ∀ n, Measurable (g n) := fun n =>
      ((((hξn n).mono (hG.1 s le_rfl) le_rfl).comp
        (f := fun q : Ω × (ℝ × ℝ) => q.1) measurable_fst).sub
        (hξm.comp (f := fun q : Ω × (ℝ × ℝ) => q.1) measurable_fst)).mul hXm
    have hcongr : ∀ n, eLpNorm (((Xn n : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
        Ω × (ℝ × ℝ) → ℝ) - fun q => ξ q.1 *
          ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) q) 2
        (P.prod (volume : Measure (ℝ × ℝ))) =
          eLpNorm (g n) 2 (P.prod (volume : Measure (ℝ × ℝ))) := by
      intro n
      refine eLpNorm_congr_ae ?_
      filter_upwards [hXn n] with q hq
      simp only [Pi.sub_apply, hq, g]
      ring
    simp_rw [hcongr]
    refine tendsto_eLpNorm_two_of_tendsto_lintegral (fun n => (hgm n).aestronglyMeasurable) ?_
    have hfin : ∫⁻ q, ‖ξ q.1 * ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
        Ω × (ℝ × ℝ) → ℝ) q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ))) ≠ ⊤ := by
      rw [lintegral_enorm_sq_eq_eLpNorm_sq _ hξX.aestronglyMeasurable]
      exact ENNReal.pow_ne_top hξX.eLpNorm_ne_top
    have hdom := tendsto_lintegral_of_dominated_convergence
      (μ := P.prod (volume : Measure (ℝ × ℝ))) (f := fun _ => 0)
      (F := fun n q => ‖g n q‖ₑ ^ 2)
      (fun q => ‖ξ q.1 * ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
        Ω × (ℝ × ℝ) → ℝ) q‖ₑ ^ 2)
      (fun n => (hgm n).enorm.pow_const 2)
      (fun n => Eventually.of_forall fun q => by
        dsimp only [g]
        gcongr
        rw [enorm_mul, enorm_mul]
        gcongr
        exact enorm_le_iff_norm_le.2 (by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          exact hξn_sub n q.1))
      hfin
      (Eventually.of_forall fun q => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hξn_ev q.1] with n hn
        simp only [g, hn, sub_self, zero_mul, enorm_zero]
        norm_num)
    simpa only [lintegral_zero] using hdom
  -- The limit lies in the closed Walsh domain.
  have hmem : hξX.toLp _ ∈ walshDomain P s G :=
    (isClosed_walshDomain P s G).mem_of_tendsto hlim (Eventually.of_forall fun n => (Xn n).2)
  refine ⟨⟨hξX.toLp _, hmem⟩, hξX.coeFn_toLp, ?_⟩
  -- `J(ξₙ X) → J(ξ X)` in `L²(ℙ)`, hence almost surely along a subsequence.
  have hJlim : Tendsto (fun n => J (Xn n)) atTop (𝓝 (J ⟨hξX.toLp _, hmem⟩)) :=
    (J.continuous.tendsto _).comp (tendsto_subtype_rng.2 hlim)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hJlim).exists_seq_tendsto_ae
  have hall : ∀ᵐ ω ∂P, ∀ n, (J (Xn n) : Ω → ℝ) ω = ξn n ω * (J X : Ω → ℝ) ω :=
    ae_all_iff.2 hJXn
  filter_upwards [hae, hall] with ω h1 h2
  have h3 : Tendsto (fun i => (J (Xn (ns i)) : Ω → ℝ) ω) atTop
      (𝓝 (ξ ω * (J X : Ω → ℝ) ω)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hns.tendsto_atTop.eventually (hξn_ev ω)] with i hi
    rw [h2, hi]
  exact tendsto_nhds_unique h1 h3

end GreensCDRP

end
