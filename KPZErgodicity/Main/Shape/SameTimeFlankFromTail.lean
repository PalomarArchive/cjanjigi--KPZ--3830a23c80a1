module

public import KPZErgodicity.Main.Shape.VelocityIntegralLaplace
public import KPZErgodicity.Main.Provider.SameTimeBounds.GreenCrossing
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.SignedRecoveryIntegrand
public import PathLaws.Measure.HalfLineRatio

@[expose] public section

namespace KPZErgodicity

/-- The exterior velocity rate has the completed-square gap used in `Bus-bnds`
(KE44); `integralQuadraticRate_le_velocityIntervalRate` supplies the full rate. -/
theorem velocityIntervalRate_exterior_gap
    (a eps : ℝ) (heps : 0 < eps) (I J : VelocityInterval)
    (ha : a ∈ velocityInterval J)
    (hcut : ∀ v ∈ velocityInterval I, v ≤ a - eps / 2 ∨ a + eps / 2 ≤ v) :
    velocityIntervalRate a I + eps ^ 2 / 8 ≤ velocityIntervalRate a J := by
  -- Completing the square bounds every exterior velocity.
  have hbound : velocityIntervalRate a I ≤ integralQuadraticRate a a - eps ^ 2 / 8 := by
    apply csSup_le
    · obtain ⟨v, hv⟩ := velocityInterval_nonempty I
      exact ⟨_, v, hv, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      have h := hcut v hv
      dsimp [integralQuadraticRate]
      rcases h with h | h <;> nlinarith [sq_nonneg (v - a + eps / 2),
        sq_nonneg (v - a - eps / 2)]
  -- The full interval contains the maximizer.
  have hfull := integralQuadraticRate_le_velocityIntervalRate a J ha
  linarith

/-- The two fixed exterior cuts have the `Bus-bnds` (KE44) rate gap. -/
theorem velocityIntervalRate_flank_gaps (kappa mu eps : ℝ) (heps : 0 < eps) :
    velocityIntervalRate mu ⟨(⊥, (mu - eps / 2 : ℝ)), EReal.bot_lt_coe _⟩ + eps ^ 2 / 8 ≤
        velocityIntervalRate mu ⟨(⊥, ⊤), by simp⟩ ∧
    velocityIntervalRate kappa ⟨((kappa + eps / 2 : ℝ), ⊤), EReal.coe_lt_top _⟩ + eps ^ 2 / 8 ≤
        velocityIntervalRate kappa ⟨(⊥, ⊤), by simp⟩ := by
  -- The full real velocity interval contains each quadratic maximizer.
  constructor
  · apply velocityIntervalRate_exterior_gap mu eps heps
    · simp [velocityInterval]
    · intro v hv
      left
      have h : (v : EReal) < (mu - eps / 2 : ℝ) := hv.2
      exact le_of_lt (EReal.coe_lt_coe_iff.mp h)
  · apply velocityIntervalRate_exterior_gap kappa eps heps
    · simp [velocityInterval]
    · intro v hv
      right
      have h : ((kappa + eps / 2 : ℝ) : EReal) < v := hv.1
      exact le_of_lt (EReal.coe_lt_coe_iff.mp h)

private theorem recovery_halfline_mass_pos
    (g : GreensCDRP.NormalizedGreenFunction) (b : ContinuousCocycle)
    (r t z q : ℝ) (hrt : r < t)
    (hpos : ∀ w q : ℝ, 0 < AppendixC.green g r w t q hrt)
    (hi : MeasureTheory.Integrable (signedRecoveryIntegrand g b r 0 r t q hrt))
    (S : Set ℝ) (hS : S = Set.Iic z ∨ S = Set.Ici z) :
    0 < ∫ w in S, signedRecoveryIntegrand g b r 0 r t q hrt w := by
  -- Kernel and exponential positivity make the integrand's support all of ℝ.
  have hp (w : ℝ) : 0 < signedRecoveryIntegrand g b r 0 r t q hrt w := by
    change 0 < AppendixC.green g r w t q hrt * Real.exp (b ((r,0),(r,w)))
    exact mul_pos (hpos w q) (Real.exp_pos _)
  have hs : Function.support (signedRecoveryIntegrand g b r 0 r t q hrt) = Set.univ := by
    ext w
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (hp w).ne'
  -- Both half-lines have positive Lebesgue measure.
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun w => (hp w).le)
    hi.integrableOn, hs]
  rcases hS with rfl | rfl
  · simp [Real.volume_Iic]
  · simp [Real.volume_Ici]

private theorem recovery_halfline_ratios
    (g : GreensCDRP.NormalizedGreenFunction) (b : ContinuousCocycle)
    (r t a c z : ℝ) (hrt : r < t) (hac : a < c)
    (hpos : ∀ w q : ℝ, 0 < AppendixC.green g r w t q hrt)
    (hcross : ∀ a c : ℝ, a < c → ∀ v w : ℝ, v < w → ∃ qv qw : ℝ,
      is_point_source_ratio g r v t a t c qv ∧
      is_point_source_ratio g r w t a t c qw ∧ qv < qw)
    (hrec : ∀ q : ℝ,
      MeasureTheory.Integrable (signedRecoveryIntegrand g b r 0 r t q hrt) ∧
      (∫ w, signedRecoveryIntegrand g b r 0 r t q hrt w) =
        Real.exp (b ((r,0),(t,q)))) :
    (∫ w in Set.Iic z, signedRecoveryIntegrand g b r 0 r t c hrt w) /
        (∫ w in Set.Iic z, signedRecoveryIntegrand g b r 0 r t a hrt w) <
      AppendixC.green g r z t c hrt / AppendixC.green g r z t a hrt ∧
    AppendixC.green g r z t c hrt / AppendixC.green g r z t a hrt <
      (∫ w in Set.Ici z, signedRecoveryIntegrand g b r 0 r t c hrt w) /
        (∫ w in Set.Ici z, signedRecoveryIntegrand g b r 0 r t a hrt w) := by
  -- Crossing gives strict monotonicity of the actual Green quotient.
  have hm : StrictMono (fun w => AppendixC.green g r w t c hrt /
      AppendixC.green g r w t a hrt) := by
    intro v w hvw
    obtain ⟨qv, qw, ⟨_, _, _, hv⟩, ⟨_, _, _, hw⟩, hlt⟩ := hcross a c hac v w hvw
    simpa only [hv, hw] using hlt
  -- Apply the accepted weighted half-line comparison to the recovery weight.
  have h := PathLaws.strict_halfLine_ratios
    (fun w => AppendixC.green g r w t c hrt)
    (fun w => AppendixC.green g r w t a hrt)
    (fun w => Real.exp (b ((r,0),(r,w)))) z
    (fun w => hpos w a) (fun w => (Real.exp_pos _).le) hm (by
      intro S hS
      exact ⟨(hrec c).1.integrableOn, (hrec a).1.integrableOn, recovery_halfline_mass_pos g b r t z a hrt hpos (hrec a).1 S hS⟩)
  exact h

/-- On the right flank, the crossing comparison and dense recovery identity imply
`Bus-bnds` (KE44) whenever the indicated recovery mass is concentrated; the inputs are
`green_crossing_provider`, `recovery_dense_integrable_ae`, and
`PathLaws.strict_halfLine_ratios`. -/
theorem same_time_right_flank_of_recovery
    (g : GreensCDRP.NormalizedGreenFunction) (b : ContinuousCocycle)
    (r t x y z eps : ℝ) (hrt : r < t) (hxy : x < y) (heps : 0 < eps)
    (hpos : ∀ w q : ℝ, 0 < AppendixC.green g r w t q hrt)
    (hcross : ∀ a c : ℝ, a < c → ∀ v w : ℝ, v < w → ∃ qv qw : ℝ,
      is_point_source_ratio g r v t a t c qv ∧
      is_point_source_ratio g r w t a t c qw ∧ qv < qw)
    (hrec : ∀ q : ℝ,
      MeasureTheory.Integrable (signedRecoveryIntegrand g b r 0 r t q hrt) ∧
      (∫ w, signedRecoveryIntegrand g b r 0 r t q hrt w) =
        Real.exp (b ((r,0),(t,q))))
    (hadd : b ((r,0),(t,x)) + b ((t,x),(t,y)) = b ((r,0),(t,y)))
    (hconc : (1 + eps)⁻¹ * Real.exp (b ((r,0),(t,x))) ≤
      ∫ w in Set.Ici z, signedRecoveryIntegrand g b r 0 r t x hrt w) :
    ∃ ratio : ℝ, is_point_source_ratio g r z t x t y ratio ∧
      ratio ≤ (1 + eps) * Real.exp (b ((t,x),(t,y))) := by
  let q := AppendixC.green g r z t y hrt / AppendixC.green g r z t x hrt
  have hq : 0 < q := div_pos (hpos z y) (hpos z x)
  refine ⟨q, ⟨hrt, hrt, hpos z x, rfl⟩, ?_⟩
  -- The accepted half-line comparison orders the quotient against the right mass.
  have hr := (recovery_halfline_ratios g b r t x y z hrt hxy hpos hcross hrec).2
  have hm := recovery_halfline_mass_pos g b r t z x hrt hpos (hrec x).1 _ (Or.inr rfl)
  have hint : q * (∫ w in Set.Ici z, signedRecoveryIntegrand g b r 0 r t x hrt w) ≤
      ∫ w in Set.Ici z, signedRecoveryIntegrand g b r 0 r t y hrt w :=
    (lt_div_iff₀ hm).mp hr |>.le
  -- Enlarge the nonnegative y mass from the right half-line to the full line.
  have hfull := MeasureTheory.setIntegral_mono_set (s := Set.Ici z) (hrec y).1.integrableOn
    (Filter.Eventually.of_forall (fun w => by
      dsimp [signedRecoveryIntegrand]
      exact mul_nonneg (hpos w y).le (Real.exp_nonneg _)))
    (Filter.Eventually.of_forall (Set.subset_univ _))
  simp only [MeasureTheory.Measure.restrict_univ, (hrec y).2] at hfull
  -- Recovery and additivity identify the full mass; concentration supplies the factor.
  have hc := mul_le_mul_of_nonneg_left hconc hq.le
  rw [← hadd, Real.exp_add] at hfull
  have hd : 0 < 1 + eps := by linarith
  have hp := Real.exp_pos (b ((r, 0), (t, x)))
  have hi : (1 + eps)⁻¹ * (1 + eps) = (1 : ℝ) := inv_mul_cancel₀ (ne_of_gt hd)
  nlinarith [mul_pos hq hp]

/-- On the left flank, the crossing comparison and dense recovery identity imply
`Bus-bnds` (KE44) whenever the indicated recovery mass is concentrated; the inputs are
`green_crossing_provider`, `recovery_dense_integrable_ae`, and
`PathLaws.strict_halfLine_ratios`. -/
theorem same_time_left_flank_of_recovery
    (g : GreensCDRP.NormalizedGreenFunction) (b : ContinuousCocycle)
    (r t x y z eps : ℝ) (hrt : r < t) (hyx : y < x) (heps : 0 < eps)
    (hpos : ∀ w q : ℝ, 0 < AppendixC.green g r w t q hrt)
    (hcross : ∀ a c : ℝ, a < c → ∀ v w : ℝ, v < w → ∃ qv qw : ℝ,
      is_point_source_ratio g r v t a t c qv ∧
      is_point_source_ratio g r w t a t c qw ∧ qv < qw)
    (hrec : ∀ q : ℝ,
      MeasureTheory.Integrable (signedRecoveryIntegrand g b r 0 r t q hrt) ∧
      (∫ w, signedRecoveryIntegrand g b r 0 r t q hrt w) =
        Real.exp (b ((r,0),(t,q))))
    (hadd : b ((r,0),(t,x)) + b ((t,x),(t,y)) = b ((r,0),(t,y)))
    (hconc : (1 + eps)⁻¹ * Real.exp (b ((r,0),(t,x))) ≤
      ∫ w in Set.Iic z, signedRecoveryIntegrand g b r 0 r t x hrt w) :
    ∃ ratio : ℝ, is_point_source_ratio g r z t x t y ratio ∧
      ratio ≤ (1 + eps) * Real.exp (b ((t,x),(t,y))) := by
  let q := AppendixC.green g r z t y hrt / AppendixC.green g r z t x hrt
  have hq : 0 < q := div_pos (hpos z y) (hpos z x)
  refine ⟨q, ⟨hrt, hrt, hpos z x, rfl⟩, ?_⟩
  -- Reverse the accepted left-half-line comparison using positive denominators.
  have hl := (recovery_halfline_ratios g b r t y x z hrt hyx hpos hcross hrec).1
  have hm := recovery_halfline_mass_pos g b r t z y hrt hpos (hrec y).1 _ (Or.inl rfl)
  have hc := (div_lt_div_iff₀ hm (hpos z y)).mp hl
  have hint : q * (∫ w in Set.Iic z, signedRecoveryIntegrand g b r 0 r t x hrt w) ≤
      ∫ w in Set.Iic z, signedRecoveryIntegrand g b r 0 r t y hrt w := by
    dsimp only [q]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (hpos z x)).mpr
    nlinarith only [hc]
  -- Enlarge the nonnegative y mass from the left half-line to the full line.
  have hfull := MeasureTheory.setIntegral_mono_set (s := Set.Iic z) (hrec y).1.integrableOn
    (Filter.Eventually.of_forall (fun w => by
      dsimp [signedRecoveryIntegrand]
      exact mul_nonneg (hpos w y).le (Real.exp_nonneg _)))
    (Filter.Eventually.of_forall (Set.subset_univ _))
  simp only [MeasureTheory.Measure.restrict_univ, (hrec y).2] at hfull
  -- Recovery and additivity identify the full mass; concentration supplies the factor.
  have hc := mul_le_mul_of_nonneg_left hconc hq.le
  rw [← hadd, Real.exp_add] at hfull
  have hd : 0 < 1 + eps := by linarith
  have hp := Real.exp_pos (b ((r, 0), (t, x)))
  have hi : (1 + eps)⁻¹ * (1 + eps) = (1 : ℝ) := inv_mul_cancel₀ (ne_of_gt hd)
  nlinarith [mul_pos hq hp]
end KPZErgodicity

end
