module

import KPZErgodicity.Main.Busemann.CesaroSignedArbitraryTiltLaw

public import GreensCDRP.GaussianAdapters.HeatKernel
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenPositive
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.IsLeftRecoveryIntegral
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.IsRightRecoveryIntegral
public import KPZErgodicity.Frozen.Main.SignedCocycle.DenseSignedLimit
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.Dini

@[expose] public section

namespace KPZErgodicity

open Filter
open scoped Topology

/-- The compact Dini step of `pr:buslim`: continuous monotone flank masses
converging pointwise to a positive continuous mass converge within any prescribed
relative error uniformly on a compact set. -/
theorem recovery_flank_compact_relative
    (K : Set RecoveryEndpoint) (hK : IsCompact K)
    (f : ℕ → RecoveryEndpoint → ℝ) (g : RecoveryEndpoint → ℝ)
    (hf : ∀ n, ContinuousOn (f n) K) (hg : ContinuousOn g K)
    (hmono : (∀ q ∈ K, Monotone (fun n => f n q)) ∨
      (∀ q ∈ K, Antitone (fun n => f n q)))
    (hlim : ∀ q ∈ K, Tendsto (fun n => f n q) atTop (𝓝 (g q)))
    (hpos : ∀ q ∈ K, 0 < g q) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q ∈ K,
      (1 - ε) * g q ≤ f n q ∧ f n q ≤ (1 + ε) * g q := by
  classical
  by_cases hne : K.Nonempty
  · -- The positive minimum turns a uniform absolute error into a relative one.
    obtain ⟨q₀, hq₀, hmin⟩ := hK.exists_isMinOn hne hg
    have hm : 0 < g q₀ := hpos q₀ hq₀
    have hu : TendstoUniformlyOn f g atTop K := by
      rcases hmono with hi | hd
      · exact Monotone.tendstoUniformlyOn_of_forall_tendsto hK hf hi hg hlim
      · exact Antitone.tendstoUniformlyOn_of_forall_tendsto hK hf hd hg hlim
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((Metric.tendstoUniformlyOn_iff.mp hu) (ε * g q₀) (mul_pos hε hm))
    refine ⟨N, ?_⟩
    intro n hn q hq
    have hd := hN n hn q hq
    rw [Real.dist_eq, abs_lt] at hd
    have hbound : ε * g q₀ ≤ ε * g q := mul_le_mul_of_nonneg_left (hmin hq) hε.le
    constructor <;> nlinarith only [hd.1, hd.2, hbound]
  · -- There is nothing to compare on the empty compact set.
    refine ⟨0, ?_⟩
    intro n hn q hq
    exact (hne ⟨q, hq⟩).elim

/-- The factor form of `recovery_flank_compact_relative`, used for the
compact flank comparison in `pr:buslim`. -/
theorem recovery_flank_compact_factor
    (K : Set RecoveryEndpoint) (hK : IsCompact K)
    (f : ℕ → RecoveryEndpoint → ℝ) (g : RecoveryEndpoint → ℝ)
    (hf : ∀ n, ContinuousOn (f n) K) (hg : ContinuousOn g K)
    (hmono : (∀ q ∈ K, Monotone (fun n => f n q)) ∨
      (∀ q ∈ K, Antitone (fun n => f n q)))
    (hlim : ∀ q ∈ K, Tendsto (fun n => f n q) atTop (𝓝 (g q)))
    (hpos : ∀ q ∈ K, 0 < g q) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q ∈ K,
      (1 + ε)⁻¹ * g q ≤ f n q ∧ f n q ≤ (1 + ε) * g q := by
  -- Choose the relative error for which the lower factor is the reciprocal.
  have hd : 0 < 1 + ε := by linarith
  have he : 0 < ε / (1 + ε) := div_pos hε hd
  obtain ⟨N, hN⟩ := recovery_flank_compact_relative K hK f g hf hg hmono hlim hpos _ he
  refine ⟨N, ?_⟩
  intro n hn q hq
  have h := hN n hn q hq
  have hid : 1 - ε / (1 + ε) = (1 + ε)⁻¹ := by
    field_simp
    ring
  have hsmall : ε / (1 + ε) ≤ ε := by
    apply (div_le_iff₀ hd).2
    nlinarith only [hε]
  have hqpos := (hpos q hq).le
  rw [hid] at h
  constructor
  · exact h.1
  · have := mul_le_mul_of_nonneg_right hsmall hqpos
    nlinarith only [h.2, this]

/-- The compact two-flank comparison in `pr:buslim`, applied to literal
untruncated recovery integrals with their continuity, order and limit inputs. -/
theorem recovery_flanks_compact_factor
    (z : GreensCDRP.NormalizedGreenFunction) (b : ContinuousCocycle)
    (c : ℕ → ContinuousCocycle) (K : Set RecoveryEndpoint) (hK : IsCompact K)
    (R L : ℕ → RecoveryEndpoint → ℝ) (r l : RecoveryEndpoint → ℝ)
    (hR : ∀ n q, is_right_recovery_integral z (c n) none q (R n q))
    (hL : ∀ n q, is_left_recovery_integral z (c n) none q (L n q))
    (hr : ∀ q, is_right_recovery_integral z b none q (r q))
    (hl : ∀ q, is_left_recovery_integral z b none q (l q))
    (hcR : ∀ n, ContinuousOn (R n) K) (hcL : ∀ n, ContinuousOn (L n) K)
    (hcr : ContinuousOn r K) (hcl : ContinuousOn l K)
    (hoR : (∀ q ∈ K, Monotone (fun n => R n q)) ∨
      (∀ q ∈ K, Antitone (fun n => R n q)))
    (hoL : (∀ q ∈ K, Monotone (fun n => L n q)) ∨
      (∀ q ∈ K, Antitone (fun n => L n q)))
    (htR : ∀ q ∈ K, Tendsto (fun n => R n q) atTop (𝓝 (r q)))
    (htL : ∀ q ∈ K, Tendsto (fun n => L n q) atTop (𝓝 (l q)))
    (hpR : ∀ q ∈ K, 0 < r q) (hpL : ∀ q ∈ K, 0 < l q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q ∈ K,
      is_right_recovery_integral z (c n) none q (R n q) ∧
      is_left_recovery_integral z (c n) none q (L n q) ∧
      is_right_recovery_integral z b none q (r q) ∧
      is_left_recovery_integral z b none q (l q) ∧
      ((1 + ε)⁻¹ * r q ≤ R n q ∧ R n q ≤ (1 + ε) * r q) ∧
      ((1 + ε)⁻¹ * l q ≤ L n q ∧ L n q ≤ (1 + ε) * l q) := by
  -- Apply Dini separately, then use one index for both half-lines.
  obtain ⟨NR, hNR⟩ := recovery_flank_compact_factor K hK R r hcR hcr hoR htR hpR ε hε
  obtain ⟨NL, hNL⟩ := recovery_flank_compact_factor K hK L l hcL hcl hoL htL hpL ε hε
  refine ⟨max NR NL, ?_⟩
  intro n hn q hq
  exact ⟨hR n q, hL n q, hr q, hl q,
    hNR n ((le_max_left _ _).trans hn) q hq,
    hNL n ((le_max_right _ _).trans hn) q hq⟩

-- Integrating an almost-everywhere order preserves each direction.
private theorem recovery_integral_sequence_order
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (f : ℕ → α → ℝ) (hf : ∀ n, MeasureTheory.Integrable (f n) μ) :
    ((∀ᵐ x ∂μ, Monotone (fun n => f n x)) → Monotone (fun n => ∫ x, f n x ∂μ)) ∧
    ((∀ᵐ x ∂μ, Antitone (fun n => f n x)) → Antitone (fun n => ∫ x, f n x ∂μ)) := by
  constructor
  · intro h a b hab
    exact MeasureTheory.integral_mono_ae (hf a) (hf b) (h.mono fun _ hw => hw hab)
  · intro h a b hab
    exact MeasureTheory.integral_mono_ae (hf b) (hf a) (h.mono fun _ hw => hw hab)

/-- The integral order and limit used in `pr:buslim`: increasing integrands
use monotone convergence, while decreasing nonnegative integrands are dominated
by the first integrable term. -/
theorem recovery_flank_integral_order_limit
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ n, MeasureTheory.Integrable (f n) μ)
    (hg : MeasureTheory.Integrable g μ)
    (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hm : (∀ᵐ x ∂μ, Monotone (fun n => f n x)) ∨
      (∀ᵐ x ∂μ, Antitone (fun n => f n x)))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ((Monotone (fun n => ∫ x, f n x ∂μ)) ∨
      (Antitone (fun n => ∫ x, f n x ∂μ))) ∧
      Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  rcases hm with hi | hd
  · -- Integrate the pointwise order and use monotone convergence.
    constructor
    · left
      exact (recovery_integral_sequence_order μ f hf).1 hi
    · exact MeasureTheory.integral_tendsto_of_tendsto_of_monotone hf hg hi ht
  · -- The first nonnegative integrand dominates all later terms.
    constructor
    · right
      exact (recovery_integral_sequence_order μ f hf).2 hd
    · apply MeasureTheory.tendsto_integral_of_dominated_convergence (f 0)
        (fun n => (hf n).aestronglyMeasurable) (hf 0) _ ht
      intro n
      filter_upwards [hd, hn n] with x hx hxpos
      rw [Real.norm_eq_abs, abs_of_nonneg hxpos]
      exact hx (Nat.zero_le n)

/-- Dense spatial order gives opposite orders for the two untruncated
integrands in `pr:buslim`. -/
theorem dense_recovery_integrand_flank_order
    (D : Set ℝ) (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (p q s : ℝ × ℝ),
      c mu (p,q) + c mu (q,s) = c mu (p,s))
    (horder : ∀ t x y : ℝ, x ≤ y → Monotone (fun mu => c mu ((t,x),(t,y))))
    (a b : DenseSlopeIndex D) (hab : a ≤ b) (q : RecoveryEndpoint) (w : ℝ) :
    (q.1.2.1 ≤ w →
      signedRecoveryIntegrand z (c a) q.1.1 q.1.2.1 q.1.1 q.1.2.2.1 q.1.2.2.2 q.2 w ≤
      signedRecoveryIntegrand z (c b) q.1.1 q.1.2.1 q.1.1 q.1.2.2.1 q.1.2.2.2 q.2 w) ∧
    (w ≤ q.1.2.1 →
      signedRecoveryIntegrand z (c b) q.1.1 q.1.2.1 q.1.1 q.1.2.2.1 q.1.2.2.2 q.2 w ≤
      signedRecoveryIntegrand z (c a) q.1.1 q.1.2.1 q.1.1 q.1.2.2.1 q.1.2.2.2 q.2 w) := by
  have ht : q.1.1 < q.1.2.2.1 := q.2
  have hg : 0 ≤ GreensCDRP.sheGreen z 1 ⟨(q.1.1,w,q.1.2.2.1,q.1.2.2.2), q.2⟩ := by
    change 0 ≤ GreensCDRP.heat (q.1.2.2.1-q.1.1) (q.1.2.2.2-w) *
      z (⟨(q.1.1,w,q.1.2.2.1,q.1.2.2.2), ht.le⟩, 1)
    exact mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr ht) _).le (hz _).le
  constructor
  · -- On the right, spatial increments increase with the slope.
    intro hw
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (horder _ _ _ hw hab)) hg
  · -- On the left, reverse the spatial increment by cocycle additivity.
    intro hw
    have hrev (p : DenseSlopeIndex D) :
        c p ((q.1.1,q.1.2.1),(q.1.1,w)) = -c p ((q.1.1,w),(q.1.1,q.1.2.1)) := by
      have h₀ := hadd p (q.1.1,q.1.2.1) (q.1.1,q.1.2.1) (q.1.1,q.1.2.1)
      have h₁ := hadd p (q.1.1,q.1.2.1) (q.1.1,w) (q.1.1,q.1.2.1)
      linarith only [h₀, h₁]
    have h := horder q.1.1 w q.1.2.1 hw hab
    rw [← neg_le_neg_iff, ← hrev, ← hrev] at h
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hg

/-- The literal one-sided `dense_signed_limit` gives the pointwise recovery
integrand limit in `pr:buslim` along any sequence in that side filter. -/
theorem dense_recovery_integrand_limit
    (D : Set ℝ) (z : GreensCDRP.NormalizedGreenFunction)
    (c : DenseSlopeIndex D → ContinuousCocycle) (b : ContinuousCocycle)
    (lam : ℝ) (sig : BusemannSign) (a : ℕ → DenseSlopeIndex D)
    (ha : Tendsto a atTop (match sig with
      | .minus => comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[<] lam)
      | .plus => comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[>] lam)))
    (hb : ∀ p, dense_signed_limit D c lam sig p (b p))
    (q : RecoveryEndpoint) (w : ℝ) :
    Tendsto (fun n => signedRecoveryIntegrand z (c (a n)) q.1.1 q.1.2.1
      q.1.1 q.1.2.2.1 q.1.2.2.2 q.2 w) atTop
      (𝓝 (signedRecoveryIntegrand z b q.1.1 q.1.2.1
        q.1.1 q.1.2.2.1 q.1.2.2.2 q.2 w)) := by
  -- Compose the one-sided cocycle limit with the chosen sequence.
  have hval : Tendsto (fun n => c (a n) ((q.1.1,q.1.2.1),(q.1.1,w))) atTop
      (𝓝 (b ((q.1.1,q.1.2.1),(q.1.1,w)))) := by
    cases sig <;> exact (hb _).comp ha
  -- The Green factor is fixed and the exponential is continuous.
  exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hval)

/-- Positive Green kernels make both literal untruncated half-line masses
strictly positive in the positive-gap setting of `pr:buslim`. -/
theorem recovery_flanks_positive
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (b : ContinuousCocycle) (q : RecoveryEndpoint) (r l : ℝ)
    (hr : is_right_recovery_integral z b none q r)
    (hl : is_left_recovery_integral z b none q l) : 0 < r ∧ 0 < l := by
  let f := signedRecoveryIntegrand z b q.1.1 q.1.2.1 q.1.1 q.1.2.2.1 q.1.2.2.2 q.2
  have ht : q.1.1 < q.1.2.2.1 := q.2
  -- The heat kernel, normalized Green function and exponential are positive.
  have hp (w : ℝ) : 0 < f w := by
    change 0 < GreensCDRP.heat (q.1.2.2.1-q.1.1) (q.1.2.2.2-w) *
      z (⟨(q.1.1,w,q.1.2.2.1,q.1.2.2.2), ht.le⟩, 1) * _
    exact mul_pos (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr ht) _)
      (hz _)) (Real.exp_pos _)
  have hs : Function.support f = Set.univ := by
    ext w
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (hp w).ne'
  -- Each half-line has positive Lebesgue measure, so its integral is positive.
  change MeasureTheory.IntegrableOn f (Set.Ici q.1.2.1) ∧ r = ∫ w in Set.Ici q.1.2.1, f w at hr
  change MeasureTheory.IntegrableOn f (Set.Iic q.1.2.1) ∧ l = ∫ w in Set.Iic q.1.2.1, f w at hl
  constructor
  · rw [hr.2, MeasureTheory.integral_pos_iff_support_of_nonneg (fun w => (hp w).le) hr.1, hs]
    simp [Real.volume_Ici]
  · rw [hl.2, MeasureTheory.integral_pos_iff_support_of_nonneg (fun w => (hp w).le) hl.1, hs]
    simp [Real.volume_Iic]

/-- The compact comparison in `pr:buslim` for slopes on both sides of a common
signed extension. The untruncated continuity input has the form of
`recovery_integrals_continuous_provider`; dense masses refer to the actual
dense cocycle, as in `recovery_dense_integrable_ae`. -/
theorem dense_recovery_flanks_compact_factor
    (D : Set ℝ) (hdense : Dense D)
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (c : DenseSlopeIndex D → ContinuousCocycle) (b : SignedCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (p q s : ℝ × ℝ),
      c mu (p,q) + c mu (q,s) = c mu (p,s))
    (horder : ∀ t x y : ℝ, x ≤ y → Monotone (fun mu => c mu ((t,x),(t,y))))
    (lam : ℝ) (hb : ∀ sig p, dense_signed_limit D c lam sig p (b lam sig p))
    (R L : DenseSlopeIndex D → C(RecoveryEndpoint, ℝ))
    (r l : BusemannSign → C(RecoveryEndpoint, ℝ))
    (hc : ∀ mu q, is_right_recovery_integral z (c mu) none q (R mu q) ∧
      is_left_recovery_integral z (c mu) none q (L mu q))
    (hs : ∀ sig q, is_right_recovery_integral z (b lam sig) none q (r sig q) ∧
      is_left_recovery_integral z (b lam sig) none q (l sig q))
    (K : Set RecoveryEndpoint) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ sig, ∃ mu : DenseSlopeIndex D,
      (match sig with | .minus => (mu : ℝ) < lam | .plus => lam < (mu : ℝ)) ∧
      ∀ q ∈ K,
        ((1 + ε)⁻¹ * r sig q ≤ R mu q ∧ R mu q ≤ (1 + ε) * r sig q) ∧
        ((1 + ε)⁻¹ * l sig q ≤ L mu q ∧ L mu q ≤ (1 + ε) * l sig q) := by
  classical
  intro sig
  -- Density gives a monotone sequence within the specified one-sided filter.
  obtain ⟨a, ha, ham, ht⟩ : ∃ a : ℕ → DenseSlopeIndex D,
      (∀ n, match sig with | .minus => (a n : ℝ) < lam | .plus => lam < (a n : ℝ)) ∧
      (Monotone a ∨ Antitone a) ∧
      Tendsto a atTop (match sig with
        | .minus => comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[<] lam)
        | .plus => comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[>] lam)) := by
    obtain ⟨left, right, hleft, hright, hsides, hleftlim, hrightlim⟩ :=
      exists_dense_slope_strict_approaches D hdense lam
    cases sig with
    | minus => exact ⟨left, fun n => (hsides n).1, Or.inl hleft.monotone, hleftlim⟩
    | plus => exact ⟨right, fun n => (hsides n).2, Or.inr hright.antitone, hrightlim⟩
  let f (d : ContinuousCocycle) (q : RecoveryEndpoint) :=
    signedRecoveryIntegrand z d q.1.1 q.1.2.1 q.1.1 q.1.2.2.1 q.1.2.2.2 q.2
  -- Transfer pointwise order and convergence to each restricted Lebesgue integral.
  have compare (S : RecoveryEndpoint → Set ℝ) (hS : ∀ q, MeasurableSet (S q))
      (F : DenseSlopeIndex D → C(RecoveryEndpoint, ℝ)) (G : C(RecoveryEndpoint, ℝ))
      (hF : ∀ mu q, MeasureTheory.IntegrableOn (f (c mu) q) (S q) ∧
        F mu q = ∫ w in S q, f (c mu) q w)
      (hG : ∀ q, MeasureTheory.IntegrableOn (f (b lam sig) q) (S q) ∧
        G q = ∫ w in S q, f (b lam sig) q w)
      (ho : (∀ q w, w ∈ S q → Monotone (fun mu => f (c mu) q w)) ∨
        (∀ q w, w ∈ S q → Antitone (fun mu => f (c mu) q w)))
      :
      ((∀ q ∈ K, Monotone (fun n => F (a n) q)) ∨
        (∀ q ∈ K, Antitone (fun n => F (a n) q))) ∧
      (∀ q ∈ K, Tendsto (fun n => F (a n) q) atTop (𝓝 (G q))) := by
    have hm : (∀ q, ∀ᵐ w ∂MeasureTheory.volume.restrict (S q),
        Monotone (fun n => f (c (a n)) q w)) ∨
        (∀ q, ∀ᵐ w ∂MeasureTheory.volume.restrict (S q),
        Antitone (fun n => f (c (a n)) q w)) := by
      rcases ho with hi | hd <;> rcases ham with hai | had
      · exact Or.inl fun q => (MeasureTheory.ae_restrict_mem (hS q)).mono
          fun w hw => (hi q w hw).comp hai
      · exact Or.inr fun q => (MeasureTheory.ae_restrict_mem (hS q)).mono
          fun w hw => (hi q w hw).comp_antitone had
      · exact Or.inr fun q => (MeasureTheory.ae_restrict_mem (hS q)).mono
          fun w hw => (hd q w hw).comp_monotone hai
      · exact Or.inl fun q => (MeasureTheory.ae_restrict_mem (hS q)).mono
          fun w hw => (hd q w hw).comp had
    have hnonneg (n : ℕ) (q : RecoveryEndpoint) (w : ℝ) : 0 ≤ f (c (a n)) q w := by
      have hgap : q.1.1 < q.1.2.2.1 := q.2
      change 0 ≤ GreensCDRP.heat (q.1.2.2.1-q.1.1) (q.1.2.2.2-w) *
        z (⟨(q.1.1,w,q.1.2.2.1,q.1.2.2.2), hgap.le⟩, 1) * _
      exact (mul_pos (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hgap) _)
        (hz _)) (Real.exp_pos _)).le
    have hlim (q : RecoveryEndpoint) : Tendsto (fun n => F (a n) q) atTop (𝓝 (G q)) := by
      simp_rw [(hF _ q).2, (hG q).2]
      exact (recovery_flank_integral_order_limit _ _ _
        (fun n => (hF (a n) q).1) (hG q).1
        (fun n => Eventually.of_forall (hnonneg n q))
        (hm.imp (fun h => h q) (fun h => h q))
        (Eventually.of_forall (dense_recovery_integrand_limit D z c (b lam sig)
          lam sig a ht (hb sig) q))).2
    -- The shared integral-order lemma transfers each direction to the masses.
    have hmass : (∀ q ∈ K, Monotone (fun n => F (a n) q)) ∨
        (∀ q ∈ K, Antitone (fun n => F (a n) q)) := by
      rcases hm with hi | hd
      · left
        intro q _
        have h := (recovery_integral_sequence_order _ (fun n => f (c (a n)) q)
          (fun n => (hF (a n) q).1)).1 (hi q)
        simpa only [(hF _ q).2] using h
      · right
        intro q _
        have h := (recovery_integral_sequence_order _ (fun n => f (c (a n)) q)
          (fun n => (hF (a n) q).1)).2 (hd q)
        simpa only [(hF _ q).2] using h
    exact ⟨hmass, fun q _ => hlim q⟩
  -- Spatial order gives opposite monotonicities on the two half-lines.
  have hord := dense_recovery_integrand_flank_order D z hz c hadd horder
  have hp (q : RecoveryEndpoint) :=
    recovery_flanks_positive z hz (b lam sig) q (r sig q) (l sig q) (hs sig q).1 (hs sig q).2
  obtain ⟨hoR, htR⟩ := compare (fun q => Set.Ici q.1.2.1) (fun _ => measurableSet_Ici)
    R (r sig) (fun mu q => (hc mu q).1) (fun q => (hs sig q).1)
    (Or.inl fun q w hw _ _ hab => (hord _ _ hab q w).1 hw)
  obtain ⟨hoL, htL⟩ := compare (fun q => Set.Iic q.1.2.1) (fun _ => measurableSet_Iic)
    L (l sig) (fun mu q => (hc mu q).2) (fun q => (hs sig q).2)
    (Or.inr fun q w hw _ _ hab => (hord _ _ hab q w).2 hw)
  -- The shared two-flank comparison selects a common threshold.
  obtain ⟨N, hN⟩ := recovery_flanks_compact_factor z (b lam sig) (fun n => c (a n)) K hK
    (fun n q => R (a n) q) (fun n q => L (a n) q) (r sig) (l sig)
    (fun n q => (hc (a n) q).1) (fun n q => (hc (a n) q).2)
    (fun q => (hs sig q).1) (fun q => (hs sig q).2)
    (fun n => (R (a n)).continuous.continuousOn) (fun n => (L (a n)).continuous.continuousOn)
    (r sig).continuous.continuousOn (l sig).continuous.continuousOn
    hoR hoL htR htL (fun q _ => (hp q).1) (fun q _ => (hp q).2) ε hε
  refine ⟨a N, ?_, ?_⟩
  · cases sig <;> exact ha N
  ·
    intro q hq
    exact ⟨(hN N le_rfl q hq).2.2.2.2.1, (hN N le_rfl q hq).2.2.2.2.2⟩

end KPZErgodicity

end
