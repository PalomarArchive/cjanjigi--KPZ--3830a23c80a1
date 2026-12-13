module

public import KPZErgodicity.Main.Busemann.ShearRatio
public import KPZErgodicity.Main.StrictEdges.StrictGreenPropagation
public import GreensCDRP.KMG.Provider.StrictTotalPositivity

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- The shear in `is_point_source_ratio_shear_ae` sends a ray of slope `lam`
to the zero ray. Its sign is negative, and this is a relation with the sheared
sample, not an equality between two ratios on the same sample. -/
theorem brownian_ray_shear_ae
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (u lam x y : ℝ) (hu : 0 < u) :
    ∀ᵐ ω ∂P.1,
      AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) ω))
          (-u) 0 0 y (by linarith) /
        AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) ω))
          (-u) 0 0 x (by linarith) =
      Real.exp (-lam * (y - x)) *
        (AppendixC.green (Z ω) (-u) (lam * u) 0 y (by linarith) /
          AppendixC.green (Z ω) (-u) (lam * u) 0 x (by linarith)) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  have hs := is_point_source_ratio_shear_ae ι U R P W hW hrecall Z hZ 0 (-lam)
  have hs' : ∀ᵐ ω ∂P.1, ∀ (a z s x t y v : ℝ),
      is_point_source_ratio (Z ω) a z s x t y v ↔
      is_point_source_ratio (Z (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) ω))
        a (z - (-lam) * (a - 0)) s (x - (-lam) * (s - 0))
        t (y - (-lam) * (t - 0))
        (Real.exp ((-lam) * (y - x) - (-lam) ^ 2 / 2 * (t - s)) * v) := by
    rw [← Measure.ae_completion]
    exact hs
  have hp := GreensCDRP.Provider.greenFunction_strict_total_positivity_ae
    HermiteSobolev.HDual P.1 W hW Z hZ
  -- Positivity certifies the literal ratio, and the shear removes the source slope.
  filter_upwards [hs', hp] with ω hs hp
  have ht : -u < (0 : ℝ) := by linarith
  have hr : is_point_source_ratio (Z ω) (-u) (lam * u) 0 x 0 y
      (AppendixC.green (Z ω) (-u) (lam * u) 0 y ht /
        AppendixC.green (Z ω) (-u) (lam * u) 0 x ht) :=
    ⟨ht, ht, strict_green_positive (Z ω) hp (-u) 0 ht (lam * u) x, rfl⟩
  have h := (hs (-u) (lam * u) 0 x 0 y _).mp hr
  rcases h with ⟨_, _, _, h⟩
  convert h.symm using 1 <;> simp only [sub_zero, mul_zero, sub_self]
  ring_nf


-- Fixed evaluation of the normalized field gives measurable physical kernels.
private theorem ray_green_measurable
    {Ω : Type*} [MeasurableSpace Ω] (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : Measurable Z) (s z t x : ℝ) (hst : s < t) :
    Measurable (fun ω => AppendixC.green (Z ω) s z t x hst) := by
  change Measurable (fun ω => GreensCDRP.heat (t - s) (x - z) *
    Z ω (⟨(s, z, t, x), hst.le⟩, 1))
  exact measurable_const.mul ((ContinuousMap.measurable_eval _).comp hZ)

/-- The marginal ray law follows from `brownian_ray_shear_ae` and the
measure-preserving canonical shear. The equality is in law. -/
theorem brownian_ray_zero_law
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (u lam x y : ℝ) (hu : 0 < u) :
    ProbabilityTheory.IdentDistrib
      (fun ω => AppendixC.green (Z ω) (-u) (lam * u) 0 y (by linarith) /
        AppendixC.green (Z ω) (-u) (lam * u) 0 x (by linarith))
      (fun ω => Real.exp (lam * (y - x)) *
        (AppendixC.green (Z ω) (-u) 0 0 y (by linarith) /
          AppendixC.green (Z ω) (-u) 0 0 x (by linarith))) P.1 P.1 := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let θ := HermiteSobolev.dualSymmetry R (.shear 0 (-lam))
  let Q := fun ω => AppendixC.green (Z ω) (-u) 0 0 y (by linarith) /
    AppendixC.green (Z ω) (-u) 0 0 x (by linarith)
  let A := fun ω => AppendixC.green (Z ω) (-u) (lam * u) 0 y (by linarith) /
    AppendixC.green (Z ω) (-u) (lam * u) 0 x (by linarith)
  have hQ : Measurable Q := (ray_green_measurable Z hZ.1 _ _ _ _ _).div
    (ray_green_measurable Z hZ.1 _ _ _ _ _)
  -- The canonical action preserves the noise measure.
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe (q : HermiteSobolev.Symmetry) :
      (G q : HermiteSobolev.HDual → HermiteSobolev.HDual) =
        HermiteSobolev.dualSymmetry R q :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG q)
  have hmp : MeasurePreserving θ P.1 P.1 := by
    have hp := HermiteSobolev.generated_dual_group_measurePreserving
      ι U R P G hG _ (Subgroup.subset_closure ⟨.shear 0 (-lam), rfl⟩)
    change MeasurePreserving (G (.shear 0 (-lam)) : HermiteSobolev.HDual → HermiteSobolev.HDual) P.1 P.1 at hp
    rw [hcoe] at hp
    exact hp
  have hid : ProbabilityTheory.IdentDistrib θ id P.1 P.1 :=
    ⟨hmp.measurable.aemeasurable, measurable_id.aemeasurable, by simpa using hmp.map_eq⟩
  have hlaw := hid.comp (hQ.const_mul (Real.exp (lam * (y - x))))
  have heq : (fun ω => Real.exp (lam * (y - x)) * Q (θ ω)) =ᵐ[P.1] A := by
    filter_upwards [brownian_ray_shear_ae ι U R P W hW hrecall Z hZ u lam x y hu] with ω hω
    change Q (θ ω) = Real.exp (-lam * (y - x)) * A ω at hω
    rw [hω, ← mul_assoc, ← Real.exp_add]
    simp only [show lam * (y - x) + -lam * (y - x) = 0 by ring, Real.exp_zero, one_mul]
  exact (ProbabilityTheory.IdentDistrib.of_ae_eq hlaw.aemeasurable_fst heq).symm.trans hlaw


/-- The two slope marginals differ by the deterministic exponential factor, by
`brownian_ray_zero_law`; no same-sample equality is asserted. -/
theorem brownian_ray_ratio_law
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (u α β x y : ℝ) (hu : 0 < u) :
    ProbabilityTheory.IdentDistrib
      (fun ω => AppendixC.green (Z ω) (-u) (β * u) 0 y (by linarith) /
        AppendixC.green (Z ω) (-u) (β * u) 0 x (by linarith))
      (fun ω => Real.exp ((β - α) * (y - x)) *
        (AppendixC.green (Z ω) (-u) (α * u) 0 y (by linarith) /
          AppendixC.green (Z ω) (-u) (α * u) 0 x (by linarith))) P.1 P.1 := by
  -- Compare both slopes with the same zero-ray law.
  have ha := brownian_ray_zero_law ι U R P W hW hrecall Z hZ u α x y hu
  have hb := brownian_ray_zero_law ι U R P W hW hrecall Z hZ u β x y hu
  have hc := ha.comp (measurable_const.mul measurable_id :
    Measurable (fun q : ℝ => Real.exp ((β - α) * (y - x)) * q))
  have he : Real.exp ((β - α) * (y - x)) * Real.exp (α * (y - x)) =
      Real.exp (β * (y - x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply hb.trans
  convert hc.symm using 1
  · funext ω
    change _ = Real.exp ((β - α) * (y - x)) * (Real.exp (α * (y - x)) * _)
    rw [← mul_assoc, he]
  · rfl


/-- Ordered sources have ordered ratios, by `strict_green_determinant` and
`strict_green_positive`, including coincident sources and endpoints. -/
theorem brownian_ray_ratio_mono (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (u α β x y : ℝ) (hu : 0 < u) (hab : α ≤ β) (hxy : x ≤ y) :
    AppendixC.green z (-u) (α * u) 0 y (by linarith) /
        AppendixC.green z (-u) (α * u) 0 x (by linarith) ≤
      AppendixC.green z (-u) (β * u) 0 y (by linarith) /
        AppendixC.green z (-u) (β * u) 0 x (by linarith) := by
  have ht : -u < (0 : ℝ) := by linarith
  have hs : α * u ≤ β * u := mul_le_mul_of_nonneg_right hab hu.le
  -- Equality cases precede the strict rank-two determinant.
  rcases hs.eq_or_lt with hs | hs
  · rw [hs]
  rcases hxy.eq_or_lt with rfl | hxy
  · simp only [div_self (ne_of_gt (strict_green_positive z hz (-u) 0 ht (α * u) x)),
      div_self (ne_of_gt (strict_green_positive z hz (-u) 0 ht (β * u) x)), le_refl]
  · apply (div_le_div_iff₀ (strict_green_positive z hz (-u) 0 ht (α * u) x)
      (strict_green_positive z hz (-u) 0 ht (β * u) x)).2
    have hd := strict_green_determinant z hz (-u) 0 ht (α * u) (β * u) x y hs hxy
    nlinarith only [hd]


/-- The bounded readout gap is nonnegative and integrable, with a uniform
expectation bound. This combines `brownian_ray_ratio_law` with the same-sample
order in `brownian_ray_ratio_mono`. -/
theorem brownian_ray_bounded_gap
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (u α β x y : ℝ) (hu : 0 < u) (hab : α ≤ β) (hxy : x ≤ y) :
    let Q := fun l ω => AppendixC.green (Z ω) (-u) (l * u) 0 y (by linarith) /
      AppendixC.green (Z ω) (-u) (l * u) 0 x (by linarith)
    let F := fun ω => Q β ω / (1 + Q β ω) - Q α ω / (1 + Q α ω)
    (∀ᵐ ω ∂P.1, 0 ≤ F ω) ∧ Integrable F P.1 ∧
      (∫ ω, F ω ∂P.1) ≤ Real.exp ((β - α) * (y - x)) - 1 := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let Q := fun l ω => AppendixC.green (Z ω) (-u) (l * u) 0 y (by linarith) /
    AppendixC.green (Z ω) (-u) (l * u) 0 x (by linarith)
  let φ := fun q : ℝ => q / (1 + q)
  let d := Real.exp ((β - α) * (y - x))
  change (∀ᵐ ω ∂P.1, 0 ≤ φ (Q β ω) - φ (Q α ω)) ∧
    Integrable (fun ω => φ (Q β ω) - φ (Q α ω)) P.1 ∧
    (∫ ω, (φ (Q β ω) - φ (Q α ω)) ∂P.1) ≤ d - 1
  have hd : 1 ≤ d := by
    dsimp [d]
    exact Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy))
  have hm (l : ℝ) : Measurable (Q l) :=
    (ray_green_measurable Z hZ.1 _ _ _ _ _).div
      (ray_green_measurable Z hZ.1 _ _ _ _ _)
  have hφ : Measurable φ := measurable_id.div (measurable_const.add measurable_id)
  have hp := GreensCDRP.Provider.greenFunction_strict_total_positivity_ae
    HermiteSobolev.HDual P.1 W hW Z hZ
  have hpos : ∀ᵐ ω ∂P.1, ∀ l, 0 ≤ Q l ω := by
    filter_upwards [hp] with ω hω l
    exact (div_pos (strict_green_positive (Z ω) hω _ _ (by linarith) _ y)
      (strict_green_positive (Z ω) hω _ _ (by linarith) _ x)).le
  have hb (q : ℝ) (hq : 0 ≤ q) : 0 ≤ φ q ∧ φ q ≤ 1 := by
    constructor
    · exact div_nonneg hq (by linarith)
    · apply (div_le_one (by linarith : 0 < 1 + q)).2
      linarith
  have hmono (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) : φ p ≤ φ q := by
    dsimp [φ]
    apply (div_le_div_iff₀ (by linarith : 0 < 1 + p) (by linarith : 0 < 1 + q)).2
    nlinarith only [hpq]
  -- Positivity and the rank-two determinant give same-sample readout order.
  have hnonneg : ∀ᵐ ω ∂P.1, 0 ≤ φ (Q β ω) - φ (Q α ω) := by
    filter_upwards [hp, hpos] with ω hω hq
    exact sub_nonneg.mpr (hmono _ _ (hq α)
      (brownian_ray_ratio_mono (Z ω) hω u α β x y hu hab hxy))
  -- Bounded readouts are integrable on the probability space.
  have hi (l : ℝ) : Integrable (fun ω => φ (Q l ω)) P.1 := by
    apply Integrable.of_bound (hφ.comp (hm l)).aestronglyMeasurable 1
    filter_upwards [hpos] with ω hq
    have h := hb (Q l ω) (hq l)
    change ‖φ (Q l ω)‖ ≤ (1 : ℝ)
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hid := brownian_ray_ratio_law ι U R P W hW hrecall Z hZ u α β x y hu
  have heq : (∫ ω, φ (Q β ω) ∂P.1) = ∫ ω, φ (d * Q α ω) ∂P.1 :=
    (hid.comp hφ).integral_eq
  -- The deterministic readout increment is bounded by d - 1 for nonnegative q.
  have hbound (q : ℝ) (hq : 0 ≤ q) : φ (d * q) - φ q ≤ d - 1 := by
    have hdq : 0 ≤ d * q := mul_nonneg (le_trans zero_le_one hd) hq
    have hden : 0 < (1 + d * q) * (1 + q) := mul_pos (by linarith) (by linarith)
    have hidentity : φ (d * q) - φ q = (d - 1) * q / ((1 + d * q) * (1 + q)) := by
      dsimp [φ]
      field_simp
      ring
    rw [hidentity]
    apply (div_le_iff₀ hden).2
    have hm1 : 0 ≤ (d - 1) * (1 + d * q + d * q * q) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith only [hm1]
  have hscaled : Integrable (fun ω => φ (d * Q α ω)) P.1 := by
    exact (hid.comp hφ).integrable_snd (hi β)
  have hupper : (∫ ω, (φ (d * Q α ω) - φ (Q α ω)) ∂P.1) ≤ d - 1 := by
    have hh := integral_mono_ae (hscaled.sub (hi α)) (integrable_const (d - 1))
      (hpos.mono fun ω hω => hbound (Q α ω) (hω α))
    simpa only [Pi.sub_apply, integral_const, Measure.real, smul_eq_mul, measure_univ, ENNReal.toReal_one, one_mul] using hh
  refine ⟨hnonneg, (hi β).sub (hi α), ?_⟩
  rw [integral_sub (hi β) (hi α), heq, ← integral_sub hscaled (hi α)]
  exact hupper

end KPZErgodicity

end
