module

public import KPZInvariance.Frozen.BI.K3Regularity.SpatialTestFunction
public import KPZInvariance.Frozen.BI.K3Regularity.SlopePairing
public import KPZInvariance.Frozen.BI.K3Regularity.ForcingAbsInsertion
public import KPZInvariance.Frozen.BI.K3Regularity.SlopeAbsInsertion
public import KPZInvariance.Mollified.Regularity.EnvelopeMoments
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import KPZInvariance.Frozen.BI.K18MainTheorem.PositiveProfile

/-! Fixed-scale mollified partition regularity, [BI-3.1a] and [BI-5.2]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance



/-- Absolute integrability of the formula for `Yε` on its positive-profile
carrier; [BI-3.1a]. This is the compact-support step of spatial IBP. -/
theorem slopePairing_integrable_provider (f : SpatialTestFunction) (z : PositiveProfile) :
    Integrable (fun x => deriv f.1 x * Real.log (z.1 x)) := by
  exact ((f.2.1.continuous_deriv (by simp)).mul
    (z.1.continuous.log (fun x => (z.2 x).ne'))).integrable_of_hasCompactSupport
      f.2.2.deriv.mul_right


/-- The spatial slope pairing is measurable in a positive profile version;
this is the environment measurability used in [BI-3.2]. -/
theorem measurable_slopePairing_version {Ω : Type*} [MeasurableSpace Ω]
    (f : SpatialTestFunction) (Z : Ω → PositiveProfile) (mZ : Measurable Z) :
    Measurable (fun ω => slopePairing f (Z ω)) := by
  have me : Measurable (fun z : ℝ × Ω => (Z z.2).1 z.1) := continuous_eval.measurable.comp
    (((measurable_subtype_coe.comp mZ).comp measurable_snd).prodMk measurable_fst)
  exact (((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst).mul
    me.log).stronglyMeasurable.integral_prod_left'.measurable.neg



/-- Ordinary spatial integration by parts for the positive `C¹` versions
in [BI-3.1a]: `Yε = ∫ f (log Zε)'`, with both integrands integrable. -/
theorem slopePairing_spatial_ibp_provider (f : SpatialTestFunction) (z : PositiveProfile)
    (hz : ContDiff ℝ 1 z.1) :
    Integrable (fun x => deriv f.1 x * Real.log (z.1 x)) ∧
    Integrable (fun x => f.1 x * deriv (fun y => Real.log (z.1 y)) x) ∧
    slopePairing f z = ∫ x, f.1 x * deriv (fun y => Real.log (z.1 y)) x := by
  -- Positivity makes the logarithm C¹; compact support makes both products integrable.
  have hl : ContDiff ℝ 1 (fun x => Real.log (z.1 x)) :=
    hz.log (fun x => (z.2 x).ne')
  have hi := slopePairing_integrable_provider f z
  have hj : Integrable (fun x => f.1 x * deriv (fun y => Real.log (z.1 y)) x) :=
    (f.2.1.continuous.mul (hl.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      f.2.2.mul_right
  have hk : Integrable (fun x => f.1 x * Real.log (z.1 x)) :=
    (f.2.1.continuous.mul hl.continuous).integrable_of_hasCompactSupport f.2.2.mul_right
  -- The compactly supported product has no boundary contribution.
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (f.2.1.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hl.differentiable (by norm_num) x).hasDerivAt) hj hi hk
  exact ⟨hi, hj, hibp.symm⟩

/-- Positive, inverse, logarithmic and absolute-insertion moments, locally
uniform at fixed `ε`; [BI-3.1a]. The single constant depends only on
`T,φ,ε,p,K` and is chosen before the probability realization, basis,
absolute start time, reference Wiener law and spatial start. All five
nonnegative moments share this finite bound. -/
theorem mollifiedPartition_fixed_scale_moments_provider
    (T : ℝ≥0) (hT : 0 < T)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (p : ℝ) (hp : 1 ≤ p) (K : Set ℝ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
        (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
        (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (s : ℝ) (ν : StandardWienerLaw), ∀ x ∈ K,
      let μ := P.comap (Subtype.val : polymerDomain S b φ ε s T ν x → Ω)
      Integrable (fun ω => (mollifiedPartition S b φ ε s T ν x ω.1).toReal ^ p) μ ∧
      Integrable (fun ω => (mollifiedPartition S b φ ε s T ν x ω.1).toReal ^ (-p)) μ ∧
      Integrable (fun ω => |Real.log
        (mollifiedPartition S b φ ε s T ν x ω.1).toReal| ^ p) μ ∧
      (∫⁻ ω, mollifiedPartition S b φ ε s T ν x ω.1 ^ p ∂μ) +
      (∫⁻ ω, mollifiedPartition S b φ ε s T ν x ω.1 ^ (-p) ∂μ) +
      (∫⁻ ω, ENNReal.ofReal |Real.log
        (mollifiedPartition S b φ ε s T ν x ω.1).toReal| ^ p ∂μ) +
      (∫⁻ ω, forcingAbsInsertion S b φ ε s T ν x ω ^ p ∂μ) +
      (∫⁻ ω, slopeAbsInsertion S b φ ε s T ν x ω ^ p ∂μ) ≤ ENNReal.ofReal C := by
  let M := fun r x : ℝ => Real.exp ((r ^ 2 - r) * (T : ℝ) * φ.covariance ε 0 / 2) *
    (4 * Real.exp ((r ^ 2 / 2) * |x| + (r ^ 2 / 2) ^ 2 * (T : ℝ) / 2))
  let N₁ := fun x : ℝ => (2 * Real.exp ((2 * p) ^ 2 * (T : ℝ) *
    (∫ z, deriv (φ.rescale ε) z ^ 2) + (2 * p) ^ 2 * (T : ℝ) * φ.covariance ε 0)) *
    (4 * Real.exp (((2 * p) ^ 2 / 2) * |x| + ((2 * p) ^ 2 / 2) ^ 2 * (T : ℝ) / 2))
  let N₂ := fun x : ℝ => (2 * Real.exp ((2 * p) ^ 2 * φ.covariance ε 0 +
    (2 * p) ^ 2 * (T : ℝ) * φ.covariance ε 0 / 2)) *
    (4 * Real.exp ((2 * p) ^ 2 * |x| + ((2 * p) ^ 2) ^ 2 * (T : ℝ) / 2))
  let B := fun x => (M p x + M (-p) x) + (M p x + M (-p) x) +
    (N₁ x + M (-2 * p) x) + (N₂ x + M (-2 * p) x)
  -- Compactness chooses one deterministic bound before any realization.
  have hB : Continuous B := by dsimp only [B, M, N₁, N₂]; fun_prop
  obtain ⟨R, hR⟩ := (hK.image hB).isBounded.exists_norm_le
  refine ⟨|R| + 1, by positivity, ?_⟩
  intro Ω ι _ _ P _ _ S b s ν x hx
  let D := polymerDomain S b φ ε s T ν x
  let μ := P.comap (Subtype.val : D → Ω)
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hpositive := mollifiedPartition_real_moment P S b φ ε hε s T hT ν x p (Or.inl hp)
  have hnegative := mollifiedPartition_real_moment P S b φ ε hε s T hT ν x (-p) (Or.inr (by linarith only [hp]))
  have hlog := (mollifiedPartition_log_moment P S b φ ε hε s T hT ν x p hp).2.2
  refine ⟨hpositive.1, hnegative.1, hlog.1, ?_⟩
  -- Transfer the ordinary moments back to their extended nonnegative formulas.
  have hpow (r : ℝ) (hr : 1 ≤ r ∨ r ≤ 0) :
      (∫⁻ ω : D, mollifiedPartition S b φ ε s T ν x ω.1 ^ r ∂μ) ≤ ENNReal.ofReal (M r x) := by
    have hm := mollifiedPartition_real_moment P S b φ ε hε s T hT ν x r hr
    have heq (ω : D) : mollifiedPartition S b φ ε s T ν x ω.1 ^ r =
        ENNReal.ofReal ((mollifiedPartition S b φ ε s T ν x ω.1).toReal ^ r) := by
      rw [← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos ω.2.1.ne' ω.2.2.ne),
        ENNReal.ofReal_toReal ω.2.2.ne]
    simp_rw [heq]
    rw [← ofReal_integral_eq_lintegral_ofReal hm.1
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg r)]
    exact ENNReal.ofReal_le_ofReal hm.2
  have hl : (∫⁻ ω : D, ENNReal.ofReal |Real.log
      (mollifiedPartition S b φ ε s T ν x ω.1).toReal| ^ p ∂μ) ≤
      ENNReal.ofReal (M p x + M (-p) x) := by
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0]
    rw [← ofReal_integral_eq_lintegral_ofReal hlog.1
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) p)]
    exact ENNReal.ofReal_le_ofReal (hlog.2.trans (add_le_add hpositive.2 hnegative.2))
  have hw := pathWeight_joint_provider P S b φ ε s T
  let G₁ := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
    |GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernelDerivative φ ε s T z.1) z.2|
  let G₂ := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
    |mollifiedSlope φ ε (S.B z.2) (z.1 ⟨T, T.2, le_rfl⟩)|
  have mG₁ : Measurable G₁ := hw.2.1.norm
  have mB : Measurable S.B := aemeasurable_iff_measurable.mp S.brownian.aemeasurable_and_zero_provider.1
  have mp : Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      (S.B z.2, z.1 ⟨T, T.2, le_rfl⟩)) :=
    (mB.comp measurable_snd).prodMk ((ContinuousMap.measurable_eval _).comp measurable_fst)
  have mG₂ : Measurable G₂ := ((mollifiedSlope_joint_measurable φ ε).comp
    (f := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => (S.B z.2, z.1 ⟨T, T.2, le_rfl⟩)) mp).norm
  -- Jensen and doubled numerator/inverse moments control both normalized insertions.
  have hf₁ := (pathWeight_forcing_annealed_moment P S b φ ε s T ν x 1 zero_le_one).2
  have hf₂ := pathWeight_slope_annealed_moment P S b φ ε s T ν x 1 zero_le_one
  have hq₁ := (pathWeight_forcing_annealed_moment P S b φ ε s T ν x (2 * p) (by positivity)).2
  have hq₂ := pathWeight_slope_annealed_moment P S b φ ε s T ν x (2 * p) (by positivity)
  have hi₁ : (∫⁻ ω : D, forcingAbsInsertion S b φ ε s T ν x ω ^ p ∂μ) ≤
      ENNReal.ofReal (N₁ x + M (-2 * p) x) := by
    have h := polymer_insertion_moment P S b φ ε hε s T hT ν x p hp G₁ mG₁
      (fun _ _ => abs_nonneg _) (by simpa only [Real.rpow_one] using hf₁.1) hq₁.1
    exact h.trans (ENNReal.ofReal_le_ofReal (add_le_add hq₁.2 le_rfl))
  have hi₂ : (∫⁻ ω : D, slopeAbsInsertion S b φ ε s T ν x ω ^ p ∂μ) ≤
      ENNReal.ofReal (N₂ x + M (-2 * p) x) := by
    have h := polymer_insertion_moment P S b φ ε hε s T hT ν x p hp G₂ mG₂
      (fun _ _ => abs_nonneg _) (by simpa only [Real.rpow_one] using hf₂.1) hq₂.1
    exact h.trans (ENNReal.ofReal_le_ofReal (add_le_add hq₂.2 le_rfl))
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add
    (hpow p (Or.inl hp)) (hpow (-p) (Or.inr (by linarith only [hp])))) hl) hi₁) hi₂
  apply hsum.trans
  have hnM (r y : ℝ) : 0 ≤ M r y := by dsimp only [M]; positivity
  have hn₁ : 0 ≤ N₁ x := by dsimp only [N₁]; positivity
  have hn₂ : 0 ≤ N₂ x := by dsimp only [N₂]; positivity
  have hadd : ENNReal.ofReal (M p x) + ENNReal.ofReal (M (-p) x) +
      ENNReal.ofReal (M p x + M (-p) x) + ENNReal.ofReal (N₁ x + M (-2 * p) x) +
      ENNReal.ofReal (N₂ x + M (-2 * p) x) = ENNReal.ofReal (B x) := by
    rw [← ENNReal.ofReal_add (hnM p x) (hnM (-p) x),
      ← ENNReal.ofReal_add (add_nonneg (hnM p x) (hnM (-p) x))
        (add_nonneg (hnM p x) (hnM (-p) x)),
      ← ENNReal.ofReal_add (by positivity) (add_nonneg hn₁ (hnM (-2 * p) x)),
      ← ENNReal.ofReal_add (by positivity) (add_nonneg hn₂ (hnM (-2 * p) x))]
  rw [hadd]
  apply ENNReal.ofReal_le_ofReal
  have hbound := hR _ (mem_image_of_mem B hx)
  exact (le_abs_self (B x)).trans (hbound.trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one)))

/-- Measurable nonnegative versions of the two absolute insertions have
`Lᵖ` spatial integrals against `|f|`; [BI-3.1a]. Each version is characterized
at each fixed start. The spatial integrability is a conclusion, not an input
to the Gaussian identities. -/
theorem mollified_insertions_spatial_moments_provider
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) :
    ∃ A₁ A₂ : ℝ → Ω → ℝ,
      Measurable (fun q : ℝ × Ω => A₁ q.1 q.2) ∧
      Measurable (fun q : ℝ × Ω => A₂ q.1 q.2) ∧
      (∀ x ω, 0 ≤ A₁ x ω ∧ 0 ≤ A₂ x ω) ∧
      (∀ x : ℝ, ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
        ∀ hω : ω ∈ polymerDomain S b φ ε s T ν x,
          ENNReal.ofReal (A₁ x ω) = forcingAbsInsertion S b φ ε s T ν x ⟨ω, hω⟩ ∧
          ENNReal.ofReal (A₂ x ω) = slopeAbsInsertion S b φ ε s T ν x ⟨ω, hω⟩) ∧
      ∀ (f : SpatialTestFunction) (p : ℝ), 1 ≤ p →
        (∀ᵐ ω ∂P, Integrable (fun x => |f.1 x| * A₁ x ω) ∧
          Integrable (fun x => |f.1 x| * A₂ x ω)) ∧
        MemLp (fun ω => ∫ x, |f.1 x| * A₁ x ω) (ENNReal.ofReal p) P ∧
        MemLp (fun ω => ∫ x, |f.1 x| * A₂ x ω) (ENNReal.ofReal p) P := by
  have hw := pathWeight_joint_provider P S b φ ε s T
  let G₁ := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
    |GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernelDerivative φ ε s T z.1) z.2|
  let G₂ := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
    |mollifiedSlope φ ε (S.B z.2) (z.1 ⟨T, T.2, le_rfl⟩)|
  have mG₁ : Measurable G₁ := hw.2.1.norm
  have mB : Measurable S.B := aemeasurable_iff_measurable.mp S.brownian.aemeasurable_and_zero_provider.1
  have mp : Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      (S.B z.2, z.1 ⟨T, T.2, le_rfl⟩)) :=
    (mB.comp measurable_snd).prodMk ((ContinuousMap.measurable_eval _).comp measurable_fst)
  have mG₂ : Measurable G₂ := ((mollifiedSlope_joint_measurable φ ε).comp
    (f := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => (S.B z.2, z.1 ⟨T, T.2, le_rfl⟩)) mp).norm
  let R := fun (G : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω → ℝ) (q : ℝ × Ω) =>
    (∫⁻ X, ENNReal.ofReal (pathWeight S b φ ε s T X q.2 * G (X, q.2))
      ∂referencePathLaw ν T q.1) / mollifiedPartition S b φ ε s T ν q.1 q.2
  have mR (G) (mg : Measurable G) : Measurable (R G) :=
    (lintegral_referencePathLaw_measurable T ν _ (hw.2.2.2.1.mul mg).ennreal_ofReal).div
      (mollifiedPartition_measurable P S b φ ε s T ν)
  let R₁ := R G₁
  let R₂ := R G₂
  have mR₁ : Measurable R₁ := mR G₁ mG₁
  have mR₂ : Measurable R₂ := mR G₂ mG₂
  -- The extended ratios are measurable everywhere and equal the insertions on their domain.
  have hEq (G) (mg : Measurable G) (x : ℝ) (ω : polymerDomain S b φ ε s T ν x) :
      (∫⁻ X, ENNReal.ofReal (G (X, ω.1)) ∂polymerLaw S b φ ε s T ν x ω) = R G (x, ω.1) := by
    rw [polymerLaw]
    exact lintegral_withDensity_normalized _ _ _ _ hw.2.2.2.1.of_uncurry_right
      (mg.comp (f := fun X => (X, ω.1)) measurable_prodMk_right)
      (fun X => (hw.2.2.2.2 X ω.1).2.1.le) _
  have hEq₁ (x : ℝ) (ω : polymerDomain S b φ ε s T ν x) :
      forcingAbsInsertion S b φ ε s T ν x ω = R₁ (x, ω.1) := hEq G₁ mG₁ x ω
  have hEq₂ (x : ℝ) (ω : polymerDomain S b φ ε s T ν x) :
      slopeAbsInsertion S b φ ε s T ν x ω = R₂ (x, ω.1) := hEq G₂ mG₂ x ω
  have hdom := mollifiedPartition_domain_ae_provider P S b φ ε hε s T hT ν
  have hmp (x : ℝ) : MeasurePreserving (Subtype.val : polymerDomain S b φ ε s T ν x → Ω)
      (P.comap Subtype.val) P := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe (hdom.2 x).1, Measure.restrict_eq_self_of_ae_mem (hdom.2 x).2.1]
  have hMom (q : ℝ) (hq : 1 ≤ q) (K : Set ℝ) (hK : IsCompact K) :
      ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K,
        (∫⁻ ω, R₁ (x, ω) ^ q ∂P) ≤ ENNReal.ofReal C ∧
        (∫⁻ ω, R₂ (x, ω) ^ q ∂P) ≤ ENNReal.ofReal C := by
    obtain ⟨C, hC, hbound⟩ := mollifiedPartition_fixed_scale_moments_provider T hT φ ε hε q hq K hK
    refine ⟨C, hC, fun x hx => ?_⟩
    have hs := (hbound P S b s ν x hx).2.2.2
    have h₁ : (∫⁻ ω, forcingAbsInsertion S b φ ε s T ν x ω ^ q ∂P.comap Subtype.val) ≤
        ENNReal.ofReal C :=
      (le_add_of_nonneg_left bot_le).trans ((le_add_of_nonneg_right bot_le).trans hs)
    have h₂ : (∫⁻ ω, slopeAbsInsertion S b φ ε s T ν x ω ^ q ∂P.comap Subtype.val) ≤
        ENNReal.ofReal C := (le_add_of_nonneg_left bot_le).trans hs
    have ht₁ := (hmp x).lintegral_comp ((mR₁.comp (f := fun ω => (x, ω)) measurable_prodMk_left).pow_const q)
    have ht₂ := (hmp x).lintegral_comp ((mR₂.comp (f := fun ω => (x, ω)) measurable_prodMk_left).pow_const q)
    simp only [Function.comp_apply] at ht₁ ht₂
    rw [← ht₁, ← ht₂]
    simp_rw [← hEq₁ x, ← hEq₂ x]
    exact ⟨h₁, h₂⟩
  let A₁ := fun x ω => (R₁ (x, ω)).toReal
  let A₂ := fun x ω => (R₂ (x, ω)).toReal
  refine ⟨A₁, A₂, mR₁.ennreal_toReal, mR₂.ennreal_toReal,
    fun _ _ => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩, ?_, ?_⟩
  · intro x
    obtain ⟨C, _, hC⟩ := hMom 1 le_rfl {x} isCompact_singleton
    have hC₁ : (∫⁻ ω, R₁ (x, ω) ∂P) < ⊤ := by
      simpa only [ENNReal.rpow_one] using (hC x (mem_singleton x)).1.trans_lt ENNReal.ofReal_lt_top
    have hC₂ : (∫⁻ ω, R₂ (x, ω) ∂P) < ⊤ := by
      simpa only [ENNReal.rpow_one] using (hC x (mem_singleton x)).2.trans_lt ENNReal.ofReal_lt_top
    filter_upwards [(hdom.2 x).2.1,
      ae_lt_top (mR₁.comp (f := fun ω => (x, ω)) measurable_prodMk_left) hC₁.ne,
      ae_lt_top (mR₂.comp (f := fun ω => (x, ω)) measurable_prodMk_left) hC₂.ne] with ω hω h₁ h₂
    exact ⟨hω, fun hω' => ⟨(ENNReal.ofReal_toReal h₁.ne).trans (hEq₁ x ⟨ω, hω'⟩).symm,
      (ENNReal.ofReal_toReal h₂.ne).trans (hEq₂ x ⟨ω, hω'⟩).symm⟩⟩
  · intro f p hp
    have hM (Q : ℝ × Ω → ℝ≥0∞) (hQ : ∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
        ∀ x ∈ tsupport f.1, (∫⁻ ω, Q (x, ω) ^ q ∂P) ≤ ENNReal.ofReal C)
        (q : ℝ) (hq : 1 ≤ q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ tsupport f.1,
          (∫⁻ ω, ENNReal.ofReal (Q (x, ω)).toReal ^ q ∂P) ≤ ENNReal.ofReal C := by
      obtain ⟨C, hC, hb⟩ := hQ q hq
      refine ⟨C, hC, fun x hx => ?_⟩
      exact (lintegral_mono fun ω => ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le
        (zero_le_one.trans hq)).trans (hb x hx)
    have hQ₁ (q : ℝ) (hq : 1 ≤ q) := hMom q hq (tsupport f.1) f.2.2
    have hsp₁ := compact_spatial_integral_memLp P (fun q => A₁ q.1 q.2) mR₁.ennreal_toReal
      (fun _ _ => ENNReal.toReal_nonneg) f.1 f.2.1.continuous f.2.2 p hp
      (hM R₁ (fun q hq => by obtain ⟨C, hC, hb⟩ := hQ₁ q hq; exact ⟨C, hC.le, fun x hx => (hb x hx).1⟩))
    have hsp₂ := compact_spatial_integral_memLp P (fun q => A₂ q.1 q.2) mR₂.ennreal_toReal
      (fun _ _ => ENNReal.toReal_nonneg) f.1 f.2.1.continuous f.2.2 p hp
      (hM R₂ (fun q hq => by obtain ⟨C, hC, hb⟩ := hQ₁ q hq; exact ⟨C, hC.le, fun x hx => (hb x hx).2⟩))
    exact ⟨hsp₁.1.and hsp₂.1, hsp₁.2, hsp₂.2⟩

/-- A measurable positive `C¹` version and its logarithmic derivative;
[BI-3.1a]. Agreement and insertion integrability are a.e. for each fixed
start, as appropriate for the basis representative. Exceptional environments
may be assigned any positive `C¹` profile. -/
theorem exists_mollifiedPartition_c1_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) :
    ∃ Z : Ω → PositiveProfile, Measurable Z ∧
      (∀ ω, ContDiff ℝ 1 (Z ω).1) ∧
      ∀ x : ℝ, ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
        ∀ hω : ω ∈ polymerDomain S b φ ε s T ν x,
          Integrable (fun X => pathWeight S b φ ε s T X ω) (referencePathLaw ν T x) ∧
          (Z ω).1 x = (mollifiedPartition S b φ ε s T ν x ω).toReal ∧
          Integrable (fun X => GaussianAnalysis.basisSeriesRepresentative b S.W
            (pathKernelDerivative φ ε s T X) ω) (polymerLaw S b φ ε s T ν x ⟨ω, hω⟩) ∧
          Integrable (fun X => mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩))
            (polymerLaw S b φ ε s T ν x ⟨ω, hω⟩) ∧
          HasDerivAt (fun y => Real.log ((Z ω).1 y))
            (∫ X, GaussianAnalysis.basisSeriesRepresentative b S.W
              (pathKernelDerivative φ ε s T X) ω +
                mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩)
              ∂polymerLaw S b φ ε s T ν x ⟨ω, hω⟩) x := by
  classical
  -- Construct the C¹ logarithmic weight before taking the Wiener average.
  obtain ⟨A, D, H, E, B, hrep, _, _, _, _, hbound, _, hi⟩ :=
    mollified_logWeight_compact_envelope_moments P S b φ ε hε s T hT ν
  obtain ⟨mA, mD, _, _, hdA, _, hrAD⟩ := hrep
  let L := fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) => Real.exp (A q.2 q.1)
  let G := fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) => D q.2 q.1
  let R := fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) => pathWeight S b φ ε s T
    (PathLaws.brownianSegment T q.1 q.2.1) q.2.2
  have mL : Measurable L :=
    (continuous_eval.measurable.comp ((mA.comp measurable_snd).prodMk measurable_fst)).exp
  have mG : Measurable G :=
    continuous_eval.measurable.comp ((mD.comp measurable_snd).prodMk measurable_fst)
  have hrL (x : ℝ) : (fun θ => L (x, θ)) =ᵐ[ν.1.toMeasure.prod P] fun θ => R (x, θ) :=
    (hrAD x).mono fun θ hθ => by
      change Real.exp (A θ x) = R (x, θ)
      rw [hθ.1, Real.exp_log ((pathWeight_joint_provider P S b φ ε s T).2.2.2.2 _ _).2.1]
  have hdL (θ : C(ℝ≥0, ℝ) × Ω) (x : ℝ) :
      HasDerivAt (fun y => L (y, θ)) (L (x, θ) * G (x, θ)) x := (hdA θ x).exp
  -- Use the coefficient-one envelopes of these same spatial representatives.
  let E₁ := E ⟨1, zero_lt_one⟩
  have hb (n : ℕ) : ∀ᵐ θ ∂ν.1.toMeasure.prod P, ∀ x ∈ Icc (-(n : ℝ)) n,
      |L (x, θ)| ≤ E₁ n θ ∧ |G (x, θ)| ≤ B n θ :=
    (hbound ⟨1, zero_lt_one⟩ n).mono fun θ hθ => by
      intro x hx
      simpa only [L, G, one_mul, abs_of_pos (Real.exp_pos _)] using hθ.2.2 x hx
  have hgood := dominated_positive_path_average ν.1.toMeasure P L G mL mG
    (fun _ _ => Real.exp_pos _) hdL (fun θ => (D θ).continuous) E₁ B hi hb
  -- A measurable null set carries the exceptional constant positive profile.
  let F := fun ω x => ∫ w, L (x, (w, ω)) ∂ν.1.toMeasure
  have mF (x : ℝ) : Measurable (fun ω => F ω x) :=
    (mL.comp (f := fun θ => (x, θ)) measurable_prodMk_left).stronglyMeasurable.integral_prod_left'.measurable
  obtain ⟨N, hN, mN, hPN⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  have hg (ω : Ω) (hn : ω ∉ N) :
      (∀ x, Integrable (fun w => L (x, (w, ω))) ν.1.toMeasure ∧
        Integrable (fun w => L (x, (w, ω)) * G (x, (w, ω))) ν.1.toMeasure ∧ 0 < F ω x) ∧
      ContDiff ℝ 1 (F ω) ∧ ∀ x, HasDerivAt (F ω) (∫ w, L (x, (w, ω)) * G (x, (w, ω)) ∂ν.1.toMeasure) x := by
    by_contra hh
    exact hn (hN hh)
  let Z₀ : Ω → C(ℝ, ℝ) := fun ω => if hn : ω ∈ N then ContinuousMap.const _ 1
    else ⟨F ω, (hg ω hn).2.1.continuous⟩
  have hpos (ω : Ω) (x : ℝ) : 0 < Z₀ ω x := by
    by_cases hn : ω ∈ N
    · simpa only [Z₀, dite_eq_left hn, ContinuousMap.const_apply] using (zero_lt_one : (0 : ℝ) < 1)
    · simpa only [Z₀, dite_eq_right hn, ContinuousMap.coe_mk] using ((hg ω hn).1 x).2.2
  have mZ₀ : Measurable Z₀ := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    have heq : (fun ω => Z₀ ω x) = N.piecewise (fun _ => 1) (fun ω => F ω x) := by
      funext ω
      by_cases hn : ω ∈ N
      · simp only [Z₀, dite_eq_left hn, ContinuousMap.const_apply, piecewise, ite_eq_left hn]
      · simp only [Z₀, dite_eq_right hn, ContinuousMap.coe_mk, piecewise, ite_eq_right hn]
    rw [heq]
    exact Measurable.piecewise mN measurable_const (mF x)
  let Z : Ω → PositiveProfile := fun ω => ⟨Z₀ ω, hpos ω⟩
  have hZc (ω : Ω) : ContDiff ℝ 1 (Z₀ ω) := by
    by_cases hn : ω ∈ N
    · simp only [Z₀, dite_eq_left hn, ContinuousMap.coe_const]
      exact contDiff_const
    · simpa only [Z₀, dite_eq_right hn, ContinuousMap.coe_mk] using (hg ω hn).2.1
  obtain ⟨A₁, A₂, _, _, _, hIns, _⟩ := mollified_insertions_spatial_moments_provider P S b φ ε hε s T hT ν
  have hdom := mollifiedPartition_domain_ae_provider P S b φ ε hε s T hT ν
  refine ⟨Z, mZ₀.subtype_mk, hZc, ?_⟩
  intro x
  have hchar : ∀ᵐ ω ∂P, ∀ᵐ w ∂ν.1.toMeasure, L (x, (w, ω)) = R (x, (w, ω)) ∧
      G (x, (w, ω)) = GaussianAnalysis.basisSeriesRepresentative b S.W
        (pathKernelDerivative φ ε s T (PathLaws.brownianSegment T x w)) ω +
        mollifiedSlope φ ε (S.B ω) (x + w T) := by
    let Q := fun θ : C(ℝ≥0, ℝ) × Ω => L (x, θ) = R (x, θ) ∧
      G (x, θ) = GaussianAnalysis.basisSeriesRepresentative b S.W
        (pathKernelDerivative φ ε s T (PathLaws.brownianSegment T x θ.1)) θ.2 +
        mollifiedSlope φ ε (S.B θ.2) (x + θ.1 T)
    have hQ : ∀ᵐ θ ∂ν.1.toMeasure.prod P, Q θ := by
      filter_upwards [hrAD x, hrL x] with θ hθ hl
      exact ⟨hl, hθ.2⟩
    have hs : ∀ᵐ q ∂P.prod ν.1.toMeasure, Q (q.2, q.1) :=
      (Measure.measurePreserving_swap (μ := P) (ν := ν.1.toMeasure)).quasiMeasurePreserving.ae hQ
    exact Measure.ae_ae_of_ae_prod hs
  filter_upwards [compl_mem_ae_iff.mpr hPN, hchar, (hdom.2 x).2.1, hIns x] with ω hn hc hd hins
  refine ⟨hd, fun hω => ?_⟩
  have hp := polymerLaw_probability_provider P S b φ ε s T ν x ⟨ω, hω⟩
  let l := fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) => pathWeight S b φ ε s T X ω
  let g₁ := fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernelDerivative φ ε s T X) ω
  let g₂ := fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) => mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩)
  have ml : Measurable l := (pathWeight_joint_provider P S b φ ε s T).2.2.2.1.comp
    (f := fun X => (X, ω)) measurable_prodMk_right
  have mg₁ : Measurable g₁ := (pathWeight_joint_provider P S b φ ε s T).2.1.comp
    (f := fun X => (X, ω)) measurable_prodMk_right
  have mg₂ : Measurable g₂ :=
    ((mollifiedHeight_smooth_provider φ ε (S.B ω)).2.1.continuous_deriv (by simp)).measurable.comp
      (ContinuousMap.measurable_eval _)
  have hi₁ : Integrable g₁ (polymerLaw S b φ ε s T ν x ⟨ω, hω⟩) := by
    apply (integrable_norm_iff mg₁.aestronglyMeasurable).mp
    have hfin : forcingAbsInsertion S b φ ε s T ν x ⟨ω, hω⟩ ≠ ⊤ := by
      rw [← (hins.2 hω).1]
      exact ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs] using
      (lintegral_ofReal_ne_top_iff_integrable mg₁.norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)).mp hfin
  have hi₂ : Integrable g₂ (polymerLaw S b φ ε s T ν x ⟨ω, hω⟩) := by
    apply (integrable_norm_iff mg₂.aestronglyMeasurable).mp
    have hfin : slopeAbsInsertion S b φ ε s T ν x ⟨ω, hω⟩ ≠ ⊤ := by
      rw [← (hins.2 hω).2]
      exact ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs] using
      (lintegral_ofReal_ne_top_iff_integrable mg₂.norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)).mp hfin
  have hnorm := integral_withDensity_normalized (referencePathLaw ν T x) l (fun X => g₁ X + g₂ X)
    ml (fun X => ((pathWeight_joint_provider P S b φ ε s T).2.2.2.2 X ω).2.1.le)
    (mollifiedPartition S b φ ε s T ν x ω) hω.1 hω.2 (hi₁.add hi₂)
  -- At the fixed start, product Fubini identifies both Wiener averages.
  have hmap := integral_map (PathLaws.measurable_segment T x).aemeasurable hp.1.aestronglyMeasurable
  have hz : Z₀ ω x = (mollifiedPartition S b φ ε s T ν x ω).toReal := by
    change (if hn : ω ∈ N then ContinuousMap.const _ 1 else ⟨F ω, (hg ω hn).2.1.continuous⟩) x = _
    rw [dite_eq_right hn]
    exact (integral_congr_ae (hc.mono fun w hw => hw.1)).trans (hmap.symm.trans hp.2.1)
  have hnum : (∫ w, L (x, (w, ω)) * G (x, (w, ω)) ∂ν.1.toMeasure) =
      ∫ X, l X * (g₁ X + g₂ X) ∂referencePathLaw ν T x := by
    have hm : AEStronglyMeasurable (fun X => l X * (g₁ X + g₂ X))
        (ν.1.toMeasure.map (PathLaws.brownianSegment T x)) := (ml.mul (mg₁.add mg₂)).aestronglyMeasurable
    have hmap' := integral_map (PathLaws.measurable_segment T x).aemeasurable hm
    refine (integral_congr_ae (hc.mono fun w hw => ?_)).trans hmap'.symm
    change L (x, (w, ω)) * G (x, (w, ω)) = R (x, (w, ω)) *
      (GaussianAnalysis.basisSeriesRepresentative b S.W (pathKernelDerivative φ ε s T (PathLaws.brownianSegment T x w)) ω +
        mollifiedSlope φ ε (S.B ω) (x + w T))
    rw [hw.1, hw.2]
  have hzder : HasDerivAt (Z₀ ω : ℝ → ℝ)
      (∫ X, l X * (g₁ X + g₂ X) ∂referencePathLaw ν T x) x := by
    simpa only [Z₀, dite_eq_right hn, ContinuousMap.coe_mk, hnum] using (hg ω hn).2.2 x
  have hlog := hzder.log (hpos ω x).ne'
  rw [hz, ← hnorm.2] at hlog
  exact ⟨hp.1, hz, hi₁, hi₂, hlog⟩

/-- The inverse-square moment transfers to any positive profile version;
this is the denominator step of [BI-5.2]. -/
theorem profile_inverse_square_integrable {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x : ℝ)
    (Z : Ω → PositiveProfile)
    (hz : ∀ᵐ ω ∂P, (Z ω).1 x = (mollifiedPartition S b φ ε s T ν x ω).toReal) :
    Integrable (fun ω => (Z ω).1 x ^ (-2 : ℝ)) P := by
  let E := polymerDomain S b φ ε s T ν x
  let μ := P.comap (Subtype.val : E → Ω)
  have hd := (mollifiedPartition_domain_ae_provider P S b φ ε hε s T hT ν).2 x
  have hmp : MeasurePreserving (Subtype.val : E → Ω) μ P := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe hd.1, Measure.restrict_eq_self_of_ae_mem hd.2.1]
  have mp : Measurable (mollifiedPartition S b φ ε s T ν x) :=
    (mollifiedPartition_measurable P S b φ ε s T ν).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun ω => (mollifiedPartition S b φ ε s T ν x ω).toReal ^ (-2 : ℝ)) P :=
    (hmp.integrable_comp (mp.ennreal_toReal.pow_const (-2 : ℝ)).aestronglyMeasurable).mp
      (mollifiedPartition_real_moment P S b φ ε hε s T hT ν x (-2) (Or.inr (by norm_num))).1
  exact hi.congr (hz.mono fun ω hω => congrArg (fun t : ℝ => t ^ (-2 : ℝ)) hω.symm)

end KPZInvariance
