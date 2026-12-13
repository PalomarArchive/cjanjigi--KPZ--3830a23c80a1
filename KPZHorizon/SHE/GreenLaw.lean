module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Setting.ExistsRegularNormalizedGreenField
public import GreensCDRP.WalshChaos.ChaosSumScaling
public import GreensCDRP.WalshChaos.ChaosIsometry
public import GreensCDRP.WalshChaos.MultipleIntegralZero
public import GreensCDRP.WalshChaos.ChaosSumMoment
public import GreensCDRP.WalshChaos.RhoKSnoc
public import GreensCDRP.Continuity.RnFieldMomentFamily
public import GreensCDRP.Chaos.Law.Covariance
public import PathLaws.Measure.FiniteEvaluationExt
public import KPZHorizon.Frozen.SHE.Green.SheShiftedGreen
public import KPZHorizon.Frozen.SHE.Green.SheReflectedGreen
public import KPZHorizon.Frozen.SHE.Green.SheRescaledGreen
public import KPZHorizon.Frozen.SHE.Green.SheUnitTemperatureGreen

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace KPZHorizon.GreenLaw

/-- The positive continuous Green field in H, Section 3.1, exists on the given noise space. -/
theorem exists_positive_green {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) :
    ∃ Z : GreensCDRP.NormalizedGreenField Ω,
      GreensCDRP.IsNormalizedGreenField P W Z ∧
      ∀ᵐ ω ∂P, ∀ β : ℝ, 0 < β →
        ∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples,
          0 < GreensCDRP.sheGreen (Z ω) β p := by
  -- Use the regular normalized field and its single positivity event.
  obtain ⟨Z, hZ, _, ⟨_, _, _, _, _, hev⟩, _⟩ :=
    GreensCDRP.exists_regular_normalizedGreenField Ω P W hW
  refine ⟨Z, hZ, ?_⟩
  filter_upwards [hev] with ω hω
  intro β _ p
  -- Restore the strictly positive heat factor.
  exact mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr p.2) _)
    (hω.2.2.2 _ _ _ _ _ p.2.le)

/-- Restoring the heat factor gives the expansion in H, `SHEchaos`. -/
theorem chaos_expansion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω)
    (_hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P,
      (∀ k : ℕ, GreensCDRP.IsMultipleWienerIntegral P W k (I k)) ∧
      ∀ β : ℝ, 0 < β → ∀ (s x t y : ℝ) (hst : s < t),
        ∃ V : Lp ℝ 2 P,
          GreensCDRP.HasChaosSeriesSum P I β (fun k q => GreensCDRP.rhoK k s x t y q) V ∧
          (fun ω => GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩) =ᵐ[P]
            (fun ω => GreensCDRP.heat (t - s) (y - x) + V ω) := by
  obtain ⟨_, I, hI, hfield⟩ := hZ
  refine ⟨I, hI, ?_⟩
  intro β _ s x t y hst
  obtain ⟨V, hV, heq⟩ := (hfield s x t y β hst.le).1 hst
  -- Multiply each positive-order kernel by the deterministic heat factor.
  have hρ := (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hst) (y - x)).ne'
  have hsum := GreensCDRP.hasChaosSeriesSum_const_mul P I β
    (GreensCDRP.heat (t - s) (y - x)) _ V hV
  have hker : (fun k q => GreensCDRP.heat (t - s) (y - x) *
      (GreensCDRP.rhoK k s x t y q / GreensCDRP.heat (t - s) (y - x))) =
      (fun k q => GreensCDRP.rhoK k s x t y q) := by
    funext k q
    exact mul_div_cancel₀ _ hρ
  rw [hker] at hsum
  refine ⟨GreensCDRP.heat (t - s) (y - x) • V, hsum, ?_⟩
  -- The zeroth chaos is the heat kernel.
  filter_upwards [heq, Lp.coeFn_smul (GreensCDRP.heat (t - s) (y - x)) V] with ω hω hsmul
  change GreensCDRP.heat (t - s) (y - x) *
    Z ω (⟨(s, x, t, y), hst.le⟩, β) = _
  rw [hω, hsmul, Pi.smul_apply, smul_eq_mul]
  ring

local instance : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
  (isOpen_lt (continuous_fst : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.1))
    continuous_snd.snd.fst).locallyCompactSpace

private theorem law_of_finite_evaluations {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)}
    (h : ∀ n (p : Fin n → ↥GreensCDRP.strictTimeOrderedQuadruples),
      IdentDistrib (fun ω i => F ω (p i)) (fun ω i => G ω (p i)) P P) :
    IdentDistrib F G P P := by
  -- Finite laws give coordinate measurability as well as path-law uniqueness.
  have hmF := PathLaws.aemeasurable_continuousMap_of_eval (U := F) (P := P)
    (fun p => (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable
      (h 1 (fun _ => p)).aemeasurable_fst)
  have hmG := PathLaws.aemeasurable_continuousMap_of_eval (U := G) (P := P)
    (fun p => (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable
      (h 1 (fun _ => p)).aemeasurable_snd)
  exact PathLaws.identDistrib_continuous_of_fin_eval hmF hmG h

private theorem law_congr {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} {f g f' g' : Ω → A} (h : IdentDistrib f g P P)
    (hf : f' =ᵐ[P] f) (hg : g' =ᵐ[P] g) : IdentDistrib f' g' P P :=
  ((IdentDistrib.of_ae_eq h.aemeasurable_fst hf.symm).symm.trans h).trans
    (IdentDistrib.of_ae_eq h.aemeasurable_snd hg.symm)

private theorem green_vector_representation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : GreensCDRP.NormalizedGreenField Ω}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P}
    (hrep : ∀ (s x t y β : ℝ) (h : s ≤ t),
      (fun ω => Z ω (⟨(s, x, t, y), h⟩, β)) =ᵐ[P]
        fun ω => 1 + V β s x t y ω)
    (n : ℕ) (p : Fin n → ↥GreensCDRP.strictTimeOrderedQuadruples) (b : Fin n → ℝ) :
    (fun ω i => GreensCDRP.sheGreen (Z ω) (b i) (p i)) =ᵐ[P]
      fun ω i => GreensCDRP.heat ((p i).1.2.2.1 - (p i).1.1)
        ((p i).1.2.2.2 - (p i).1.2.1) *
        (1 + V (b i) (p i).1.1 (p i).1.2.1 (p i).1.2.2.1 (p i).1.2.2.2 ω) := by
  filter_upwards [ae_all_iff.mpr (fun i => hrep (p i).1.1 (p i).1.2.1
    (p i).1.2.2.1 (p i).1.2.2.2 (b i) (p i).2.le)] with ω hω
  funext i
  exact congrArg (_ * ·) (hω i)

/-- Translation preserves the continuous Green-field law (H, `thm:Zinvar`(i)). -/
theorem shift_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (_hβ : 0 < β) (u a : ℝ) :
    IdentDistrib (fun ω => GreensCDRP.sheGreen (Z ω) β)
      (fun ω => sheShiftedGreen (Z ω) β u a) P P := by
  obtain ⟨I, hI, V, hV, hrep⟩ := hZ.exists_chaosFamily
  apply law_of_finite_evaluations
  intro n p
  let q : Fin n → ↥GreensCDRP.strictTimeOrderedQuadruples := fun i =>
    ⟨((p i).1.1 + u, (p i).1.2.1 + a, (p i).1.2.2.1 + u, (p i).1.2.2.2 + a),
      add_lt_add_of_lt_of_le (p i).2 (le_refl u)⟩
  -- Apply the cited finite joint chaos law with one common integral family.
  have hd := (GreensCDRP.normalized_chaos_shift_joint_identDistrib P W I n
    (fun i => (p i).1.1) (fun i => (p i).1.2.1)
    (fun i => (p i).1.2.2.1) (fun i => (p i).1.2.2.2) (fun _ => β) u a
    (fun i => V β (p i).1.1 (p i).1.2.1 (p i).1.2.2.1 (p i).1.2.2.2)
    (fun i => V β (q i).1.1 (q i).1.2.1 (q i).1.2.2.1 (q i).1.2.2.2)
    hW (fun k _ => hI k) (fun i => (p i).2)
    (fun i => hV _ _ _ _ _ (p i).2.le)
    (fun i => hV _ _ _ _ _ (q i).2.le)).2
  -- Restore the heat factors and lift the finite evaluations to continuous maps.
  exact law_congr hd.symm (green_vector_representation hrep n p (fun _ => β))
    (green_vector_representation hrep n q (fun _ => β))

/-- Spatial reflection preserves the continuous Green-field law (H, `thm:Zinvar`(ii)). -/
theorem reflection_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (_hβ : 0 < β) :
    IdentDistrib (fun ω => GreensCDRP.sheGreen (Z ω) β)
      (fun ω => sheReflectedGreen (Z ω) β) P P := by
  obtain ⟨I, hI, V, hV, hrep⟩ := hZ.exists_chaosFamily
  apply law_of_finite_evaluations
  intro n p
  let q : Fin n → ↥GreensCDRP.strictTimeOrderedQuadruples := fun i =>
    ⟨((p i).1.1, -(p i).1.2.1, (p i).1.2.2.1, -(p i).1.2.2.2), (p i).2⟩
  -- Reflect all endpoints jointly in the cited chaos covariance theorem.
  have hd := (GreensCDRP.normalized_chaos_spaceReflection_joint_identDistrib P W I n
    (fun i => (p i).1.1) (fun i => (p i).1.2.1)
    (fun i => (p i).1.2.2.1) (fun i => (p i).1.2.2.2) (fun _ => β)
    (fun i => V β (p i).1.1 (p i).1.2.1 (p i).1.2.2.1 (p i).1.2.2.2)
    (fun i => V β (q i).1.1 (q i).1.2.1 (q i).1.2.2.1 (q i).1.2.2.2)
    hW (fun k _ => hI k) (fun i => (p i).2)
    (fun i => hV _ _ _ _ _ (p i).2.le)
    (fun i => hV _ _ _ _ _ (q i).2.le)).2
  exact law_congr hd.symm (green_vector_representation hrep n p (fun _ => β))
    (green_vector_representation hrep n q (fun _ => β))

/-- Parabolic dilation preserves the Green-field law (H, `thm:Zinvar`(iii)). -/
theorem scaling_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (_hβ : 0 < β)
    (lam : ℝ) (hlam : 0 < lam) :
    IdentDistrib (fun ω => GreensCDRP.sheGreen (Z ω) β)
      (fun ω => sheRescaledGreen (Z ω) β lam hlam) P P := by
  obtain ⟨I, hI, V, hV, hrep⟩ := hZ.exists_chaosFamily
  apply law_of_finite_evaluations
  intro n p
  let q : Fin n → ↥GreensCDRP.strictTimeOrderedQuadruples := fun i =>
    ⟨(lam ^ 2 * (p i).1.1, lam * (p i).1.2.1,
      lam ^ 2 * (p i).1.2.2.1, lam * (p i).1.2.2.2),
      mul_lt_mul_of_pos_left (p i).2 (pow_pos hlam 2)⟩
  -- The finite joint law already includes the Jacobian heat prefactor.
  have hd := (GreensCDRP.normalized_chaos_parabolic_joint_identDistrib P W I n
    (fun i => (p i).1.1) (fun i => (p i).1.2.1)
    (fun i => (p i).1.2.2.1) (fun i => (p i).1.2.2.2) (fun _ => β) lam
    (fun i => V β (p i).1.1 (p i).1.2.1 (p i).1.2.2.1 (p i).1.2.2.2)
    (fun i => V (β / Real.sqrt lam) (q i).1.1 (q i).1.2.1 (q i).1.2.2.1 (q i).1.2.2.2)
    hW (fun k _ => hI k) (fun i => (p i).2) hlam
    (fun i => hV _ _ _ _ _ (p i).2.le)
    (fun i => hV _ _ _ _ _ (q i).2.le)).2
  apply law_congr hd.symm (green_vector_representation hrep n p (fun _ => β))
  filter_upwards [green_vector_representation hrep n q (fun _ => β / Real.sqrt lam)]
    with ω hω
  funext i
  exact congrArg (lam * ·) (congrFun hω i)

/-- The unit-temperature law is H, `Zeq`, the dilation with factor `β²`. -/
theorem unit_temperature_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (hβ : 0 < β) :
    IdentDistrib (fun ω => GreensCDRP.sheGreen (Z ω) β)
      (fun ω => sheUnitTemperatureGreen (Z ω) β hβ) P P := by
  have hs := scaling_law P W hW Z hZ β hβ (β ^ 2) (pow_pos hβ 2)
  have heq : (fun ω => sheRescaledGreen (Z ω) β (β ^ 2) (pow_pos hβ 2)) =
      (fun ω => sheUnitTemperatureGreen (Z ω) β hβ) := by
    funext ω
    apply ContinuousMap.ext
    intro p
    have hb : β / Real.sqrt (β ^ 2) = 1 := by
      rw [Real.sqrt_sq hβ.le, div_self hβ.ne']
    simp only [sheRescaledGreen, sheUnitTemperatureGreen, ContinuousMap.smul_apply,
      ContinuousMap.comp_apply, hb, show (β ^ 2) ^ 2 = β ^ 4 by ring]
  rw [heq] at hs
  exact hs

private theorem chaos_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ k, GreensCDRP.IsMultipleWienerIntegral P W k (I k))
    (β s x t y : ℝ) (V : Lp ℝ 2 P)
    (hV : GreensCDRP.HasChaosSeriesSum P I β
      (fun k q => GreensCDRP.rhoK k s x t y q / GreensCDRP.heat (t - s) (y - x)) V) :
    (∫ ω, V ω ∂P) = 0 := by
  obtain ⟨g, hg, hlim⟩ := hV
  -- Represent the constant zeroth chaos by one fixed L² vector.
  obtain ⟨one, hone, hconst⟩ :=
    GreensCDRP.exists_multipleWienerIntegral_zero_eq_smul P W (I 0) (hI 0)
  have hc : MemLp (fun _ : Fin 0 → ℝ × ℝ => (1 : ℝ)) 2 volume := memLp_const 1
  let c := hc.toLp (fun _ => (1 : ℝ))
  have hIc : I 0 c = one := by
    simpa only [one_smul] using hconst c 1 hc.coeFn_toLp
  have hcorder : ∀ᵐ q ∂(volume : Measure (Fin 0 → ℝ × ℝ)),
      ¬ StrictMono (fun i => (q i).1) → c q = 0 := by
    exact Filter.Eventually.of_forall (fun q h => (h (fun i => i.elim0)).elim)
  -- The kernels are time ordered, so every positive chaos is orthogonal to one.
  have hzero (k : ℕ) (hk : 1 ≤ k) : inner ℝ one (I k (g k)) = 0 := by
    have horder : ∀ᵐ q ∂(volume : Measure (Fin k → ℝ × ℝ)),
        ¬ StrictMono (fun i => (q i).1) → g k q = 0 := by
      filter_upwards [hg k hk] with q hq hnot
      rw [hq]
      have hr : GreensCDRP.rhoK k s x t y q = 0 := by
        apply le_antisymm _ (GreensCDRP.rhoK_nonneg k s x t y q)
        exact le_of_not_gt (fun h => hnot ((GreensCDRP.rhoK_pos_iff k s x t y q).mp h).2.1)
      rw [hr, zero_div]
    rw [← hIc]
    exact GreensCDRP.inner_multipleWienerIntegral_eq_zero_of_ne P W hW I hI 0 k
      (by omega) c (g k) hcorder horder
  have hpartial (n : ℕ) : inner ℝ one
      (∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g k)) = 0 := by
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro k hk
    rw [inner_smul_right, hzero k (Finset.mem_Icc.mp hk).1, mul_zero]
  -- Pass the scalar inner product through the L² limit.
  have hinner : inner ℝ one V = 0 := by
    apply tendsto_nhds_unique ((continuous_const.inner continuous_id).tendsto V |>.comp hlim)
    simpa only [Function.comp_def, id_eq, hpartial] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))
  rw [L2.inner_def] at hinner
  convert hinner using 1
  apply integral_congr_ae
  filter_upwards [hone] with ω hω
  simp only [hω, RCLike.inner_apply, conj_trivial, mul_one]

/-- The heat kernel is the first moment (H, `SHEchaos`, zeroth chaos). -/
theorem first_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (_hβ : 0 < β)
    (s x t y : ℝ) (hst : s < t) :
    Integrable (fun ω => GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩) P ∧
      (∫ ω, GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩ ∂P) =
        GreensCDRP.heat (t - s) (y - x) := by
  obtain ⟨_, I, hI, hfield⟩ := hZ
  obtain ⟨V, hV, heq⟩ := (hfield s x t y β hst.le).1 hst
  have hiV := MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2) (Lp.memLp V)
  have hi := ((integrable_const (1 : ℝ)).add hiV).const_mul
    (GreensCDRP.heat (t - s) (y - x))
  have he : (fun ω => GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩) =ᵐ[P]
      fun ω => GreensCDRP.heat (t - s) (y - x) * (1 + V ω) := by
    filter_upwards [heq] with ω hω
    exact congrArg (_ * ·) hω
  refine ⟨hi.congr he.symm, ?_⟩
  -- The positive-order sum is centered; only the deterministic term remains.
  rw [integral_congr_ae he, integral_const_mul,
    integral_add (integrable_const 1) hiV, chaos_mean_zero P W hW I hI β s x t y V hV]
  simp only [integral_const, probReal_univ, one_smul, add_zero, mul_one]

/-- The second moment is bounded uniformly on bounded durations (H, `thm:Zinvar`(iv),
with the duration dependence prescribed by KH-E30). -/
theorem second_moment_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (_hβ : 0 < β)
    (T₀ : ℝ) (_hT₀ : 0 < T₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s x t y : ℝ) (hst : s < t), t - s ≤ T₀ →
      Integrable (fun ω => GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩ ^ 2) P ∧
      (∫ ω, GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩ ^ 2 ∂P) ≤
        C * GreensCDRP.heat (t - s) (y - x) ^ 2 := by
  -- Use the accepted chaos moment estimate, with a duration-dependent constant.
  obtain ⟨C, hC, hpoint⟩ := GreensCDRP.exists_chaos_sum_abs_moment_bound_uniform 2
    (by norm_num)
  refine ⟨C * Real.exp (C * β ^ 4 * T₀), mul_pos hC (Real.exp_pos _), ?_⟩
  intro s x t y hst hT
  obtain ⟨_, I, hI, hfield⟩ := hZ
  obtain ⟨V, hV, heq⟩ := (hfield s x t y β hst.le).1 hst
  have hconst : MemLp (fun _ : Ω => (1 : ℝ)) 2 P := memLp_const 1
  have hmem : MemLp (fun ω => 1 + V ω) 2 P := hconst.add (Lp.memLp V)
  have hi : Integrable (fun ω => (1 + V ω) ^ 2) P := hmem.integrable_sq
  have hb := hpoint Ω P W hW I hI s x t y β V hst.le hV
  -- Convert the nonnegative second-moment bound to the real integral.
  have hb' : ENNReal.ofReal (∫ ω, (1 + V ω) ^ 2 ∂P) ≤
      ENNReal.ofReal (C * Real.exp (C * β ^ 4 * (t - s))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (fun ω => sq_nonneg (1 + V ω)))]
    simpa only [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] using hb
  have hbR : (∫ ω, (1 + V ω) ^ 2 ∂P) ≤ C * Real.exp (C * β ^ 4 * T₀) := by
    apply ((ENNReal.ofReal_le_ofReal_iff (mul_pos hC (Real.exp_pos _)).le).mp hb').trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hT (mul_nonneg hC.le (pow_nonneg (by positivity) 4)))
  -- Restore the square of the heat factor, including integrability.
  have he : (fun ω => GreensCDRP.sheGreen (Z ω) β ⟨(s, x, t, y), hst⟩ ^ 2) =ᵐ[P]
      fun ω => GreensCDRP.heat (t - s) (y - x) ^ 2 * (1 + V ω) ^ 2 := by
    filter_upwards [heq] with ω hω
    change (GreensCDRP.heat (t - s) (y - x) *
      Z ω (⟨(s, x, t, y), hst.le⟩, β)) ^ 2 = _
    rw [hω, mul_pow]
  refine ⟨(hi.const_mul _).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hbR (sq_nonneg _)).trans_eq (mul_comm _ _)

end KPZHorizon.GreenLaw

end
