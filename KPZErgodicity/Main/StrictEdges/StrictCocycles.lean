module

public import KPZErgodicity.Main.StrictEdges.StrictGreenPropagation

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

/-- Unequal ordered cocycles have strictly ordered spatial increments, by
`strict_green_recovery`. -/
theorem strict_ordered_cocycles (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (b₀ b₁ : ContinuousCocycle)
    (hadd₀ : ∀ p q v, b₀ (p,q) + b₀ (q,v) = b₀ (p,v))
    (hadd₁ : ∀ p q v, b₁ (p,q) + b₁ (q,v) = b₁ (p,v))
    (hrec₀ : ∀ s x r t y (hrt : r < t),
      Integrable (signedRecoveryIntegrand z b₀ s x r t y hrt) ∧
      Real.exp (b₀ ((s,x),(t,y))) = ∫ w, signedRecoveryIntegrand z b₀ s x r t y hrt w)
    (hrec₁ : ∀ s x r t y (hrt : r < t),
      Integrable (signedRecoveryIntegrand z b₁ s x r t y hrt) ∧
      Real.exp (b₁ ((s,x),(t,y))) = ∫ w, signedRecoveryIntegrand z b₁ s x r t y hrt w)
    (horder : ∀ t x y : ℝ, x < y → b₀ ((t,x),(t,y)) ≤ b₁ ((t,x),(t,y)))
    (hne : b₀ ≠ b₁) :
    ∀ t x y : ℝ, x < y → b₀ ((t,x),(t,y)) < b₁ ((t,x),(t,y)) := by
  classical
  -- Choose an edge on which the two maps differ.
  have hw : ∃ p : (ℝ × ℝ) × (ℝ × ℝ), b₀ p ≠ b₁ p := by
    by_contra h
    apply hne
    ext p
    exact not_exists.mp h p |> not_not.mp
  obtain ⟨⟨p,q⟩, hpq⟩ := hw
  intro t x y hxy
  let r := min t (min p.1 q.1) - 1
  have hrt : r < t := by dsimp [r]; linarith [min_le_left t (min p.1 q.1)]
  have hrp : r < p.1 := by
    dsimp [r]; linarith [min_le_right t (min p.1 q.1), min_le_left p.1 q.1]
  have hrq : r < q.1 := by
    dsimp [r]; linarith [min_le_right t (min p.1 q.1), min_le_right p.1 q.1]
  -- Equality at the earlier time would propagate to both witness endpoints.
  have hdiff : ∃ u, b₀ ((r,0),(r,u)) ≠ b₁ ((r,0),(r,u)) := by
    by_contra h
    have heq : ∀ u, b₀ ((r,0),(r,u)) = b₁ ((r,0),(r,u)) := by
      intro u
      exact not_not.mp (not_exists.mp h u)
    have hanchor (v : ℝ × ℝ) (hrv : r < v.1) :
        b₀ ((r,0),v) = b₁ ((r,0),v) := by
      apply Real.exp_injective
      rw [(hrec₀ r 0 r v.1 v.2 hrv).2, (hrec₁ r 0 r v.1 v.2 hrv).2]
      apply integral_congr_ae
      filter_upwards with u
      unfold signedRecoveryIntegrand
      rw [heq u]
    have hp := hanchor p hrp
    have hq := hanchor q hrq
    have ha := hadd₀ (r,0) p q
    have hb := hadd₁ (r,0) p q
    exact hpq (by linarith)
  -- Additivity converts weak edge order into monotonicity of the ratio.
  have hmono : Monotone (fun u => Real.exp (b₁ ((r,0),(r,u))) /
      Real.exp (b₀ ((r,0),(r,u)))) := by
    intro a b hab
    dsimp only
    rw [← Real.exp_sub, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    rcases hab.eq_or_lt with h | h
    · subst b; exact le_rfl
    · have h₀ := hadd₀ (r,0) (r,a) (r,b)
      have h₁ := hadd₁ (r,0) (r,a) (r,b)
      have ho := horder r a b h
      linarith
  -- The ratio equals one at zero and differs somewhere.
  have hstrict : ∃ a b, a < b ∧ Real.exp (b₁ ((r,0),(r,a))) /
      Real.exp (b₀ ((r,0),(r,a))) < Real.exp (b₁ ((r,0),(r,b))) /
      Real.exp (b₀ ((r,0),(r,b))) := by
    obtain ⟨u, hu⟩ := hdiff
    have hne' : Real.exp (b₁ ((r,0),(r,u))) / Real.exp (b₀ ((r,0),(r,u))) ≠
        Real.exp (b₁ ((r,0),(r,0))) / Real.exp (b₀ ((r,0),(r,0))) := by
      have h₀ := hadd₀ (r,0) (r,0) (r,0)
      have h₁ := hadd₁ (r,0) (r,0) (r,0)
      rw [← Real.exp_sub, ← Real.exp_sub]
      intro he
      have he' := Real.exp_injective he
      apply hu
      linarith
    rcases lt_trichotomy u 0 with h | h | h
    · exact ⟨u, 0, h, lt_of_le_of_ne (hmono h.le) hne'⟩
    · subst u; exact (hne' rfl).elim
    · exact ⟨0, u, h, lt_of_le_of_ne (hmono h.le) (Ne.symm hne')⟩
  -- Strict Green recovery propagates the strict ratio to the target time.
  have hc := strict_green_recovery z hz b₁ b₀ r 0 r t hrt hmono hstrict x y hxy
    (hrec₁ r 0 r t x hrt).1 (hrec₀ r 0 r t x hrt).1
    (hrec₁ r 0 r t y hrt).1 (hrec₀ r 0 r t y hrt).1
    (hrec₁ r 0 r t x hrt).2.symm (hrec₀ r 0 r t x hrt).2.symm
    (hrec₁ r 0 r t y hrt).2.symm (hrec₀ r 0 r t y hrt).2.symm
  rw [← Real.exp_sub, ← Real.exp_sub] at hc
  have hc' := Real.exp_lt_exp.mp hc
  have h₀ := hadd₀ (r,0) (t,x) (t,y)
  have h₁ := hadd₁ (r,0) (t,x) (t,y)
  linarith

/-- Reversing an edge reverses the strict order from `strict_ordered_cocycles`. -/
theorem strict_ordered_cocycles_reverse (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (b₀ b₁ : ContinuousCocycle)
    (hadd₀ : ∀ p q v, b₀ (p,q) + b₀ (q,v) = b₀ (p,v))
    (hadd₁ : ∀ p q v, b₁ (p,q) + b₁ (q,v) = b₁ (p,v))
    (hrec₀ : ∀ s x r t y (hrt : r < t),
      Integrable (signedRecoveryIntegrand z b₀ s x r t y hrt) ∧
      Real.exp (b₀ ((s,x),(t,y))) = ∫ w, signedRecoveryIntegrand z b₀ s x r t y hrt w)
    (hrec₁ : ∀ s x r t y (hrt : r < t),
      Integrable (signedRecoveryIntegrand z b₁ s x r t y hrt) ∧
      Real.exp (b₁ ((s,x),(t,y))) = ∫ w, signedRecoveryIntegrand z b₁ s x r t y hrt w)
    (horder : ∀ t x y : ℝ, x < y → b₀ ((t,x),(t,y)) ≤ b₁ ((t,x),(t,y)))
    (hne : b₀ ≠ b₁) :
    ∀ t x y : ℝ, y < x → b₁ ((t,x),(t,y)) < b₀ ((t,x),(t,y)) := by
  intro t x y hyx
  have h := strict_ordered_cocycles z hz b₀ b₁ hadd₀ hadd₁ hrec₀ hrec₁ horder hne t y x hyx
  have h₀ := hadd₀ (t,y) (t,x) (t,y)
  have h₁ := hadd₁ (t,y) (t,x) (t,y)
  have hz₀ := hadd₀ (t,y) (t,y) (t,y)
  have hz₁ := hadd₁ (t,y) (t,y) (t,y)
  linarith

end KPZErgodicity
