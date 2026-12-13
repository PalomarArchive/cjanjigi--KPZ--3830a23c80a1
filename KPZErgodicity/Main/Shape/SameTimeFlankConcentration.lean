module

public import KPZErgodicity.Main.Shape.SameTimeFlankFromTail
public import KPZErgodicity.Main.Shape.BusemannVelocityFromShape

@[expose] public section

namespace KPZErgodicity

/-- The cone in `Bus-bnds` (KE44) puts the excluded half-lines inside the fixed
exterior velocity intervals of `velocityIntervalRate_flank_gaps`. -/
theorem same_time_flank_exterior_subset (kappa mu eps lam z : ℝ)
    (r : Set.Iio (0 : ℝ))
    (hlam : lam ∈ Set.Icc (kappa + eps) (mu - eps))
    (hcone : |z / |r.1| - lam| < eps / 2) :
    Set.Iio z ⊆ velocitySourceInterval
        ⟨(⊥, (mu - eps / 2 : ℝ)), EReal.bot_lt_coe _⟩ r ∧
    Set.Ioi z ⊆ velocitySourceInterval
        ⟨((kappa + eps / 2 : ℝ), ⊤), EReal.coe_lt_top _⟩ r := by
  -- The cone bounds the velocity of the cut strictly between the two exteriors.
  have ha : 0 < |r.1| := abs_pos.mpr (ne_of_lt r.2)
  have hc := abs_lt.mp hcone
  constructor
  · intro w hw
    have hwz : w / |r.1| < z / |r.1| := (div_lt_div_iff_of_pos_right ha).2 hw
    change (⊥ : EReal) < (w / |r.1| : ℝ) ∧
      ((w / |r.1| : ℝ) : EReal) < (mu - eps / 2 : ℝ)
    constructor
    · exact EReal.bot_lt_coe _
    · apply EReal.coe_lt_coe_iff.mpr
      linarith [hlam.2]
  · intro w hw
    have hwz : z / |r.1| < w / |r.1| := (div_lt_div_iff_of_pos_right ha).2 hw
    change (((kappa + eps / 2 : ℝ) : EReal) < (w / |r.1| : ℝ)) ∧
      ((w / |r.1| : ℝ) : EReal) < ⊤
    constructor
    · apply EReal.coe_lt_coe_iff.mpr
      linarith [hlam.1]
    · exact EReal.coe_lt_top _


open Filter MeasureTheory
open scoped Topology

/-- A strict interval-rate gap makes the literal Busemann exterior mass a
uniformly small fraction of its full mass, by `busemann_integral_shape_from_shapes`
and `velocityIntervalRate_flank_gaps` (KE42 and KE44). -/
theorem busemann_exterior_mass_of_rate_gap (g : PositiveGreenFunction)
    (b : SignedCocycle) (mu : ℝ) (sig : BusemannSign) (I : VelocityInterval)
    (hg : Tendsto (greenExpandingBoxError g 1) atTop (𝓝 0))
    (hb : Tendsto (cocycleExpandingBoxError (b mu sig) mu 1) atTop (𝓝 0))
    (C d theta : ℝ) (hC : 0 < C) (hd : 0 < d) (htheta : 0 < theta)
    (hgap : velocityIntervalRate mu I + d ≤
      velocityIntervalRate mu ⟨(⊥, ⊤), by simp⟩) :
    ∃ R : Set.Iio (0 : ℝ), ∀ r : Set.Iio (0 : ℝ), r.1 ≤ R.1 →
      ∀ t ∈ Set.Icc (-C) C, ∀ x ∈ Set.Icc (-C) C,
        ∀ hrt : r.1 < t,
          IntegrableOn (busemannVelocityIntegrand g.1 b mu sig r.1 t x hrt)
              (velocitySourceInterval I r) ∧
          Integrable (busemannVelocityIntegrand g.1 b mu sig r.1 t x hrt) ∧
          (∫ w in velocitySourceInterval I r,
              busemannVelocityIntegrand g.1 b mu sig r.1 t x hrt w) ≤
            theta * ∫ w, busemannVelocityIntegrand g.1 b mu sig r.1 t x hrt w := by
  -- Apply the literal shape transfer to the exterior and the full interval.
  let J : VelocityInterval := ⟨(⊥, ⊤), by simp⟩
  obtain ⟨R₁, h₁⟩ := busemann_integral_shape_from_shapes g b mu sig hg hb I C hC
    (d / 8) (by positivity)
  obtain ⟨R₂, h₂⟩ := busemann_integral_shape_from_shapes g b mu sig hg hb J C hC
    (d / 8) (by positivity)
  let K : ℝ := (2 * (|mu| + 4) * C + |Real.log theta| + 1) / (d / 2)
  let R : Set.Iio (0 : ℝ) := ⟨min (min R₁.1 R₂.1) (-K),
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) R₁.2⟩
  refine ⟨R, ?_⟩
  intro r hr t ht x hx hrt
  have hr₁ : r.1 ≤ R₁.1 := hr.trans (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr₂ : r.1 ≤ R₂.1 := hr.trans (le_trans (min_le_left _ _) (min_le_right _ _))
  obtain ⟨m₁, ⟨_, hi₁, hm₁⟩, hu, _⟩ := h₁ r hr₁ t ht x hx
  obtain ⟨m₂, ⟨_, hi₂, hm₂⟩, _, hl⟩ := h₂ r hr₂ t ht x hx
  have hJ : velocitySourceInterval J r = Set.univ := by
    ext w
    simp [velocitySourceInterval, velocityInterval, J]
  rw [hJ, Measure.restrict_univ] at hm₂
  rw [hJ, integrableOn_univ] at hi₂
  refine ⟨hi₁, hi₂, ?_⟩
  -- The linear rate gap absorbs the bounded terminal error and log tolerance.
  have ha : K ≤ |r.1| := by
    have h := hr.trans (min_le_right (min R₁.1 R₂.1) (-K))
    rw [abs_of_neg r.2]
    linarith
  have hK : (d / 2) * K = 2 * (|mu| + 4) * C + |Real.log theta| + 1 := by
    dsimp [K]
    field_simp
  have hx' : |x| ≤ C := abs_le.mpr hx
  have hxbound : (|mu| + 4) * |x| ≤ (|mu| + 4) * C :=
    mul_le_mul_of_nonneg_left hx' (by positivity)
  have hscale := mul_le_mul_of_nonneg_left ha (show 0 ≤ d / 2 by positivity)
  have hlog : Real.log m₁.1 ≤ Real.log theta + Real.log m₂.1 := by
    have hgap' := mul_le_mul_of_nonneg_left hgap (abs_nonneg r.1)
    have hlogabs := neg_abs_le (Real.log theta)
    nlinarith [hK, mul_nonneg hd.le (abs_nonneg r.1)]
  -- Exponentiating converts the logarithmic estimate to the mass inequality.
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add, Real.exp_log htheta, Real.exp_log m₁.2, Real.exp_log m₂.2] at hexp
  simpa only [← hm₁, ← hm₂] using hexp


private theorem integral_complement_concentration (f : ℝ → ℝ) (S E : Set ℝ)
    (hS : MeasurableSet S) (hi : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hsub : Sᶜ ⊆ E) (eps : ℝ) (heps : 0 < eps)
    (hsmall : (∫ x in E, f x) ≤ (eps / (1 + eps)) * ∫ x, f x) :
    (1 + eps)⁻¹ * (∫ x, f x) ≤ ∫ x in S, f x := by
  -- Monotonicity bounds the excluded mass by the fixed exterior mass.
  have hmono := setIntegral_mono_set hi.integrableOn
    (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall hsub)
  have hsplit := integral_add_compl hS hi
  have hfactor : eps / (1 + eps) + (1 + eps)⁻¹ = 1 := by
    have hne : 1 + eps ≠ 0 := by linarith
    field_simp
    ring
  have htotal : 0 ≤ ∫ x, f x := integral_nonneg hn
  nlinarith [mul_nonneg htotal (show 0 ≤ (1 + eps)⁻¹ by positivity)]

/-- The two fixed exterior masses concentrate the literal recovery integrals
on the complementary half-lines in `Bus-bnds` (KE44), using
`busemann_exterior_mass_of_rate_gap` and `velocityIntervalRate_flank_gaps`. -/
theorem same_time_flank_concentration
    (g : PositiveGreenFunction) (lower upper : ContinuousCocycle)
    (kappa mu eps C : ℝ) (heps : 0 < eps) (hC : 0 < C)
    (hg : Tendsto (greenExpandingBoxError g 1) atTop (𝓝 0))
    (hlower : Tendsto (cocycleExpandingBoxError lower kappa 1) atTop (𝓝 0))
    (hupper : Tendsto (cocycleExpandingBoxError upper mu 1) atTop (𝓝 0)) :
    ∃ R : Set.Iio (0 : ℝ), ∀ r : Set.Iio (0 : ℝ), r.1 ≤ R.1 →
      ∀ t ∈ Set.Icc (-C) C, ∀ x ∈ Set.Icc (-C) C,
      ∀ (lam z : ℝ), lam ∈ Set.Icc (kappa + eps) (mu - eps) →
        |z / |r.1| - lam| < eps / 2 → ∀ hrt : r.1 < t,
        Integrable (signedRecoveryIntegrand g.1 upper r.1 0 r.1 t x hrt) ∧
        Integrable (signedRecoveryIntegrand g.1 lower r.1 0 r.1 t x hrt) ∧
        IntegrableOn (signedRecoveryIntegrand g.1 upper r.1 0 r.1 t x hrt) (Set.Ici z) ∧
        IntegrableOn (signedRecoveryIntegrand g.1 lower r.1 0 r.1 t x hrt) (Set.Iic z) ∧
        (1 + eps)⁻¹ * (∫ w, signedRecoveryIntegrand g.1 upper r.1 0 r.1 t x hrt w) ≤
          ∫ w in Set.Ici z, signedRecoveryIntegrand g.1 upper r.1 0 r.1 t x hrt w ∧
        (1 + eps)⁻¹ * (∫ w, signedRecoveryIntegrand g.1 lower r.1 0 r.1 t x hrt w) ≤
          ∫ w in Set.Iic z, signedRecoveryIntegrand g.1 lower r.1 0 r.1 t x hrt w := by
  let bu : SignedCocycle := fun _ _ => upper
  let bl : SignedCocycle := fun _ _ => lower
  let Iu : VelocityInterval := ⟨(⊥, (mu - eps / 2 : ℝ)), EReal.bot_lt_coe _⟩
  let Il : VelocityInterval := ⟨((kappa + eps / 2 : ℝ), ⊤), EReal.coe_lt_top _⟩
  have hgaps := velocityIntervalRate_flank_gaps kappa mu eps heps
  have htheta : 0 < eps / (1 + eps) := div_pos heps (by linarith)
  -- Apply the strict gaps with one tolerance and one cutoff for each slope.
  obtain ⟨Ru, hu⟩ := busemann_exterior_mass_of_rate_gap g bu mu .minus Iu hg
    hupper C (eps ^ 2 / 8) (eps / (1 + eps)) hC (by positivity) htheta hgaps.1
  obtain ⟨Rl, hl⟩ := busemann_exterior_mass_of_rate_gap g bl kappa .minus Il hg
    hlower C (eps ^ 2 / 8) (eps / (1 + eps)) hC (by positivity) htheta hgaps.2
  let R : Set.Iio (0 : ℝ) := ⟨min Ru.1 Rl.1, lt_of_le_of_lt (min_le_left _ _) Ru.2⟩
  refine ⟨R, ?_⟩
  intro r hr t ht x hx lam z hlam hcone hrt
  have hru : r.1 ≤ Ru.1 := hr.trans (min_le_left _ _)
  have hrl : r.1 ≤ Rl.1 := hr.trans (min_le_right _ _)
  obtain ⟨_, hiu, hmassu⟩ := hu r hru t ht x hx hrt
  obtain ⟨_, hil, hmassl⟩ := hl r hrl t ht x hx hrt
  have hsets := same_time_flank_exterior_subset kappa mu eps lam z r hlam hcone
  -- Identify the literal velocity integrands with the recovery integrands.
  have hequ : busemannVelocityIntegrand g.1 bu mu .minus r.1 t x hrt =
      signedRecoveryIntegrand g.1 upper r.1 0 r.1 t x hrt := by
    funext w
    rfl
  have heql : busemannVelocityIntegrand g.1 bl kappa .minus r.1 t x hrt =
      signedRecoveryIntegrand g.1 lower r.1 0 r.1 t x hrt := by
    funext w
    rfl
  rw [hequ] at hiu hmassu
  rw [heql] at hil hmassl
  -- The complement of each desired half-line is inside its fixed exterior.
  refine ⟨hiu, hil, hiu.integrableOn, hil.integrableOn, ?_⟩
  constructor
  · apply integral_complement_concentration _ _ _ measurableSet_Ici hiu
    · intro w
      rw [← hequ]
      exact (busemannVelocityIntegrand_pos g bu mu .minus r.1 t x w hrt).le
    · simpa only [Set.compl_Ici] using hsets.1
    · exact heps
    · exact hmassu
  · apply integral_complement_concentration _ _ _ measurableSet_Iic hil
    · intro w
      rw [← heql]
      exact (busemannVelocityIntegrand_pos g bl kappa .minus r.1 t x w hrt).le
    · simpa only [Set.compl_Iic] using hsets.2
    · exact heps
    · exact hmassl


/-- The deterministic same-time `Bus-bnds` (KE44) follows from the literal
recovery identities, fixed Green and cocycle shape bounds, and the accepted
`same_time_right_flank_of_recovery` and `same_time_left_flank_of_recovery`. -/
theorem same_time_flank_bounds_of_shapes
    (g : PositiveGreenFunction) (lower upper : ContinuousCocycle)
    (kappa mu eps C : ℝ) (heps : 0 < eps) (hC : 0 < C)
    (hg : Tendsto (greenExpandingBoxError g 1) atTop (𝓝 0))
    (hlower : Tendsto (cocycleExpandingBoxError lower kappa 1) atTop (𝓝 0))
    (hupper : Tendsto (cocycleExpandingBoxError upper mu 1) atTop (𝓝 0))
    (haddlower : ∀ p q v : ℝ × ℝ, lower (p,q) + lower (q,v) = lower (p,v))
    (haddupper : ∀ p q v : ℝ × ℝ, upper (p,q) + upper (q,v) = upper (p,v))
    (hcross : ∀ (r t : ℝ), r < t → ∀ a c : ℝ, a < c → ∀ v w : ℝ, v < w →
      ∃ qv qw : ℝ, is_point_source_ratio g.1 r v t a t c qv ∧
        is_point_source_ratio g.1 r w t a t c qw ∧ qv < qw)
    (hrec : ∀ (b : ContinuousCocycle), (b = lower ∨ b = upper) →
      ∀ (r t q : ℝ) (hrt : r < t),
        Integrable (signedRecoveryIntegrand g.1 b r 0 r t q hrt) ∧
        (∫ w, signedRecoveryIntegrand g.1 b r 0 r t q hrt w) =
          Real.exp (b ((r,0),(t,q)))) :
    ∃ R : Set.Iio (-C), ∀ lam ∈ Set.Icc (kappa + eps) (mu - eps),
      ∀ t ∈ Set.Icc (-C) C, ∀ x ∈ Set.Icc (-C) C,
      ∀ r : ℝ, r ≤ R.1 → ∀ z : ℝ, |z / r + lam| < eps / 2 →
        (∀ y : ℝ, x < y → ∃ ratio : ℝ, is_point_source_ratio g.1 r z t x t y ratio ∧
          ratio ≤ (1 + eps) * Real.exp (upper ((t,x),(t,y)))) ∧
        (∀ y : ℝ, y < x → ∃ ratio : ℝ, is_point_source_ratio g.1 r z t x t y ratio ∧
          ratio ≤ (1 + eps) * Real.exp (lower ((t,x),(t,y)))) := by
  -- The concentration cutoff is shared by both fixed slopes and all cone directions.
  obtain ⟨R₀, hR₀⟩ := same_time_flank_concentration g lower upper kappa mu eps C
    heps hC hg hlower hupper
  let R : Set.Iio (-C) := ⟨min R₀.1 (-C - 1),
    lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  refine ⟨R, ?_⟩
  intro lam hlam t ht x hx r hr z hcone
  have hr0 : r < 0 := by have hcut : R.1 < -C := R.2; linarith
  have hrt : r < t := by have hcut : R.1 < -C := R.2; linarith [ht.1]
  let rn : Set.Iio (0 : ℝ) := ⟨r, hr0⟩
  have hrR : rn.1 ≤ R₀.1 := hr.trans (min_le_left _ _)
  have hc : |z / |rn.1| - lam| < eps / 2 := by
    have heq : z / |rn.1| - lam = -(z / r + lam) := by
      dsimp [rn]
      rw [abs_of_neg hr0, div_neg]
      ring
    rw [heq, abs_neg]
    exact hcone
  obtain ⟨_, _, _, _, hcu, hcl⟩ := hR₀ rn hrR t ht x hx lam z hlam hc hrt
  -- Positivity of the Green kernel and literal recovery identify the full masses.
  have hpos : ∀ w q : ℝ, 0 < AppendixC.green g.1 r w t q hrt := by
    intro w q
    change 0 < GreensCDRP.heat (t-r) (q-w) *
      GreensCDRP.normalizedGreen g.1 1 r w t q hrt.le
    exact mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrt) _)
      (g.2 ⟨(r,w,t,q), hrt.le⟩)
  have hru := hrec upper (Or.inr rfl) r t
  have hrl := hrec lower (Or.inl rfl) r t
  rw [(hru x hrt).2] at hcu
  rw [(hrl x hrt).2] at hcl
  -- Crossing and additivity turn the half-line masses into point-source bounds.
  constructor
  · intro y hxy
    exact same_time_right_flank_of_recovery g.1 upper r t x y z eps hrt hxy heps
      hpos (hcross r t hrt) (fun q => hru q hrt) (haddupper _ _ _) hcu
  · intro y hyx
    exact same_time_left_flank_of_recovery g.1 lower r t x y z eps hrt hyx heps
      hpos (hcross r t hrt) (fun q => hrl q hrt) (haddlower _ _ _) hcl

end KPZErgodicity

end
