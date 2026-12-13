module

public import KPZErgodicity.Main.Busemann.DenseSpatialSideProfiles
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.SignedRecoveryIntegrand
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenPositive
public import GreensCDRP.GaussianAdapters.HeatKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.Dini

@[expose] public section

namespace KPZErgodicity

open Filter MeasureTheory
open scoped Topology

/-- The reference-point subtraction in `foofifoo` transfers two dense signed
limits to the increment between their endpoints. -/
theorem dense_signed_limit_sub_reference (D : Set ℝ)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (x y z : ℝ × ℝ),
      c mu (x,y) + c mu (y,z) = c mu (x,z))
    (lam : ℝ) (sig : BusemannSign) (p q z : ℝ × ℝ) (u v : ℝ)
    (hp : dense_signed_limit D c lam sig (z,p) u)
    (hq : dense_signed_limit D c lam sig (z,q) v) :
    dense_signed_limit D c lam sig (p,q) (v - u) := by
  -- Subtract the two limits, and identify the difference by additivity.
  cases sig <;> simp only [dense_signed_limit] at hp hq ⊢
  all_goals
    apply (hq.sub hp).congr'
    filter_upwards with mu
    have h := hadd mu z p q
    linarith

/-- The spatial ordering in `foofifoo` bounds pinned increments by two
flank increments, including the reversed spatial orientation. -/
theorem dense_pinned_increment_flank (D : Set ℝ)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (x y z : ℝ × ℝ),
      c mu (x,y) + c mu (y,z) = c mu (x,z))
    (horder : ∀ t x y : ℝ, x ≤ y →
      Monotone (fun mu => c mu ((t,x),(t,y))))
    (r w : ℝ) (a b mu : DenseSlopeIndex D) (ha : a ≤ mu) (hb : mu ≤ b) :
    c mu ((r,0),(r,w)) ≤ max (c a ((r,0),(r,w))) (c b ((r,0),(r,w))) := by
  -- For negative w reverse the ordered increment using additivity.
  by_cases hw : 0 ≤ w
  · exact (horder r 0 w hw hb).trans (le_max_right _ _)
  · have hrev (p : DenseSlopeIndex D) :
        c p ((r,0),(r,w)) = -c p ((r,w),(r,0)) := by
      have h₀ := hadd p (r,0) (r,0) (r,0)
      have h₁ := hadd p (r,0) (r,w) (r,0)
      linarith only [h₀, h₁]
    have h := horder r w 0 (le_of_not_ge hw) ha
    rw [← neg_le_neg_iff, ← hrev, ← hrev] at h
    exact h.trans (le_max_left _ _)

-- Dominated convergence for a pinned profile along one dense-side filter.
private theorem anchored_limit_of_filter (D : Set ℝ)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (x y z : ℝ × ℝ),
      c mu (x,y) + c mu (y,z) = c mu (x,z))
    (horder : ∀ t x y : ℝ, x ≤ y →
      Monotone (fun mu => c mu ((t,x),(t,y))))
    (r t y : ℝ) (K : ℝ → ℝ) (hK : Continuous K)
    (hKnonneg : ∀ w, 0 ≤ K w) (hKpos : 0 < K 0)
    (hrec : ∀ mu, Integrable (fun w => K w * Real.exp (c mu ((r,0),(r,w)))) ∧
      (∫ w, K w * Real.exp (c mu ((r,0),(r,w)))) =
        Real.exp (c mu ((r,0),(t,y))))
    (F : C(ℝ, ℝ))
    (l : Filter (DenseSlopeIndex D)) [l.NeBot] [l.IsCountablyGenerated]
    (hlim : ∀ w, Tendsto (fun mu => c mu ((r,0),(r,w))) l (𝓝 (F w)))
    (a b : DenseSlopeIndex D) (hab : ∀ᶠ mu in l, a ≤ mu ∧ mu ≤ b) :
    Integrable (fun w => K w * Real.exp (F w)) ∧
    0 < (∫ w, K w * Real.exp (F w)) ∧
    Tendsto (fun mu => c mu ((r,0),(t,y))) l
      (𝓝 (Real.log (∫ w, K w * Real.exp (F w)))) := by
  let A : ℝ → ℝ := fun w => K w * Real.exp (c a ((r,0),(r,w)))
  let B : ℝ → ℝ := fun w => K w * Real.exp (c b ((r,0),(r,w)))
  let G : DenseSlopeIndex D → ℝ → ℝ := fun mu w =>
    K w * Real.exp (c mu ((r,0),(r,w)))
  let g : ℝ → ℝ := fun w => K w * Real.exp (F w)
  -- Monotonicity and antisymmetry give the two-flank majorant.
  have hbound (mu : DenseSlopeIndex D) (hm : a ≤ mu ∧ mu ≤ b) (w : ℝ) :
      G mu w ≤ A w + B w := by
    have h := dense_pinned_increment_flank D c hadd horder r w a b mu hm.1 hm.2
    have hexp : Real.exp (c mu ((r,0),(r,w))) ≤
        Real.exp (c a ((r,0),(r,w))) + Real.exp (c b ((r,0),(r,w))) := by
      calc
        _ ≤ Real.exp (max (c a ((r,0),(r,w))) (c b ((r,0),(r,w)))) := Real.exp_le_exp.mpr h
        _ = max (Real.exp (c a ((r,0),(r,w)))) (Real.exp (c b ((r,0),(r,w)))) := by
          rcases le_total (c a ((r,0),(r,w))) (c b ((r,0),(r,w))) with h | h
          · rw [max_eq_right h, max_eq_right (Real.exp_le_exp.mpr h)]
          · rw [max_eq_left h, max_eq_left (Real.exp_le_exp.mpr h)]
        _ ≤ _ := max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
          (le_add_of_nonneg_left (Real.exp_pos _).le)
    dsimp only [G, A, B]
    nlinarith only [mul_nonneg (hKnonneg w) (sub_nonneg.mpr hexp)]
  -- Continuity gives measurability, and the signed spatial limits give pointwise convergence.
  have hcontG (mu : DenseSlopeIndex D) : Continuous (G mu) := by
    exact hK.mul (Real.continuous_exp.comp ((c mu).continuous.comp (by fun_prop)))
  have hcontg : Continuous g := hK.mul (Real.continuous_exp.comp F.continuous)
  have hpoint (w : ℝ) : Tendsto (fun mu => G mu w) l (𝓝 (g w)) :=
    tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp (hlim w))
  -- Pass the majorant through the nontrivial filter and obtain integrability.
  have hboundg (w : ℝ) : g w ≤ A w + B w := by
    apply le_of_tendsto (hpoint w)
    filter_upwards [hab] with mu hm
    exact hbound mu hm w
  have hnonneg (w : ℝ) : 0 ≤ g w := mul_nonneg (hKnonneg w) (Real.exp_pos _).le
  have hmajor : Integrable (fun w => A w + B w) := (hrec a).1.add (hrec b).1
  have hg : Integrable g := hmajor.mono' hcontg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg w)]; exact hboundg w)
  -- Strict positivity at zero and continuity give positive total mass.
  have hpositive : 0 < ∫ w, g w := by
    apply integral_pos_of_integrable_nonneg_nonzero hcontg hg hnonneg (x := 0)
    exact ne_of_gt (mul_pos hKpos (Real.exp_pos _))
  -- Dominated convergence applies to the whole countably generated filter.
  have hint : Tendsto (fun mu => ∫ w, G mu w) l (𝓝 (∫ w, g w)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => A w + B w)
    · exact Filter.Eventually.of_forall fun mu => (hcontG mu).aestronglyMeasurable
    · filter_upwards [hab] with mu hm
      exact Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hKnonneg w) (Real.exp_pos _).le)]
        exact hbound mu hm w
    · exact hmajor
    · exact Filter.Eventually.of_forall hpoint
  -- Dense recovery identifies the logarithm of each approximating mass.
  have hlog := Real.continuousAt_log (ne_of_gt hpositive)
  have hresult := hlog.tendsto.comp hint
  refine ⟨hg, hpositive, ?_⟩
  apply hresult.congr'
  filter_upwards with mu
  change Real.log (∫ w, K w * Real.exp (c mu ((r,0),(r,w)))) = _
  rw [(hrec mu).2, Real.log_exp]

/-- The anchored Green integral in `foofifoo` is positive and gives the
literal signed dense limit, using `extended_dense_real_recovery_ae` as the
source of the dense recovery hypothesis. -/
theorem dense_signed_anchored_green_limit (D : Set ℝ) (hdense : Dense D)
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (x y z : ℝ × ℝ),
      c mu (x,y) + c mu (y,z) = c mu (x,z))
    (horder : ∀ t x y : ℝ, x ≤ y →
      Monotone (fun mu => c mu ((t,x),(t,y))))
    (hrec : ∀ (mu : DenseSlopeIndex D) (r t y : ℝ) (hrt : r < t),
      Integrable (signedRecoveryIntegrand z (c mu) r 0 r t y hrt) ∧
      (∫ w, signedRecoveryIntegrand z (c mu) r 0 r t y hrt w) =
        Real.exp (c mu ((r,0),(t,y))))
    (r t y lam : ℝ) (hrt : r < t) (sig : BusemannSign)
    (F : C(ℝ, ℝ)) (hpin : F 0 = 0)
    (hF : ∀ w, dense_signed_limit D c lam sig ((r,0),(r,w)) (F w - F 0)) :
    Integrable (fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩ * Real.exp (F w)) ∧
    0 < (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩ * Real.exp (F w)) ∧
    dense_signed_limit D c lam sig ((r,0),(t,y))
      (Real.log (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩ * Real.exp (F w))) := by
  -- Choose strict dense flanks around the target slope.
  obtain ⟨a, haD, ha⟩ := hdense.exists_between (sub_lt_self lam zero_lt_one)
  obtain ⟨b, hbD, hb⟩ := hdense.exists_between (lt_add_one lam)
  let aD : DenseSlopeIndex D := ⟨a, haD⟩
  let bD : DenseSlopeIndex D := ⟨b, hbD⟩
  let K : ℝ → ℝ := fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩
  have hK : Continuous K := (GreensCDRP.sheGreen z 1).continuous.comp
    (show Continuous (fun w : ℝ => (⟨(r,w,t,y), hrt⟩ :
      GreensCDRP.strictTimeOrderedQuadruples)) from by fun_prop)
  have hKpos (w : ℝ) : 0 < K w := by
    change 0 < GreensCDRP.heat (t-r) (y-w) * z (⟨(r,w,t,y), hrt.le⟩, 1)
    exact mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrt) _) (hz _)
  have hrec' (mu : DenseSlopeIndex D) :
      Integrable (fun w => K w * Real.exp (c mu ((r,0),(r,w)))) ∧
      (∫ w, K w * Real.exp (c mu ((r,0),(r,w)))) =
        Real.exp (c mu ((r,0),(t,y))) := hrec mu r t y hrt
  -- Apply dominated convergence on the corresponding literal side filter.
  cases sig with
  | minus =>
    let l := comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[<] lam)
    let _ : l.NeBot := dense_slope_left_neBot D hdense lam
    have hab : ∀ᶠ mu in l, aD ≤ mu ∧ mu ≤ bD := by
      filter_upwards [Filter.preimage_mem_comap (Ioo_mem_nhdsLT ha.2)] with mu hmu
      change a ≤ (mu : ℝ) ∧ (mu : ℝ) ≤ b
      exact ⟨le_of_lt hmu.1, le_of_lt (lt_trans hmu.2 hb.1)⟩
    have hlim (w : ℝ) : Tendsto (fun mu => c mu ((r,0),(r,w))) l (𝓝 (F w)) := by
      simpa only [dense_signed_limit, hpin, sub_zero] using hF w
    exact anchored_limit_of_filter D c hadd horder r t y K hK
      (fun w => (hKpos w).le) (hKpos 0) hrec' F l hlim aD bD hab
  | plus =>
    let l := comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[>] lam)
    let _ : l.NeBot := dense_slope_right_neBot D hdense lam
    have hab : ∀ᶠ mu in l, aD ≤ mu ∧ mu ≤ bD := by
      filter_upwards [Filter.preimage_mem_comap (Ioo_mem_nhdsGT hb.1)] with mu hmu
      change a ≤ (mu : ℝ) ∧ (mu : ℝ) ≤ b
      exact ⟨le_of_lt (lt_trans ha.2 hmu.1), le_of_lt hmu.2⟩
    have hlim (w : ℝ) : Tendsto (fun mu => c mu ((r,0),(r,w))) l (𝓝 (F w)) := by
      simpa only [dense_signed_limit, hpin, sub_zero] using hF w
    exact anchored_limit_of_filter D c hadd horder r t y K hK
      (fun w => (hKpos w).le) (hKpos 0) hrec' F l hlim aD bD hab

/-- The common-reference Green representation in `foofifoo` applies to all
endpoint orders, using `dense_signed_anchored_green_limit` at both endpoints. -/
theorem dense_signed_green_reference (D : Set ℝ) (hdense : Dense D)
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (x y z : ℝ × ℝ),
      c mu (x,y) + c mu (y,z) = c mu (x,z))
    (horder : ∀ t x y : ℝ, x ≤ y →
      Monotone (fun mu => c mu ((t,x),(t,y))))
    (hrec : ∀ (mu : DenseSlopeIndex D) (r t y : ℝ) (hrt : r < t),
      Integrable (signedRecoveryIntegrand z (c mu) r 0 r t y hrt) ∧
      (∫ w, signedRecoveryIntegrand z (c mu) r 0 r t y hrt w) =
        Real.exp (c mu ((r,0),(t,y))))
    (r s t x y lam : ℝ) (hrs : r < s) (hrt : r < t) (sig : BusemannSign)
    (F : C(ℝ, ℝ)) (hpin : F 0 = 0)
    (hF : ∀ w, dense_signed_limit D c lam sig ((r,0),(r,w)) (F w - F 0)) :
    Integrable (fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,s,x), hrs⟩ * Real.exp (F w)) ∧
    0 < (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,s,x), hrs⟩ * Real.exp (F w)) ∧
    Integrable (fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩ * Real.exp (F w)) ∧
    0 < (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩ * Real.exp (F w)) ∧
    dense_signed_limit D c lam sig ((s,x),(t,y))
      (Real.log (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩ * Real.exp (F w)) -
       Real.log (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,s,x), hrs⟩ * Real.exp (F w))) := by
  -- Subtract the two anchored logarithmic limits by cocycle additivity.
  have hs := dense_signed_anchored_green_limit D hdense z hz c hadd horder hrec
    r s x lam hrs sig F hpin hF
  have ht := dense_signed_anchored_green_limit D hdense z hz c hadd horder hrec
    r t y lam hrt sig F hpin hF
  exact ⟨hs.1, hs.2.1, ht.1, ht.2.1,
    dense_signed_limit_sub_reference D c hadd lam sig (s,x) (t,y) (r,0) _ _ hs.2.2 ht.2.2⟩

/-- Compact spatial truncations of the anchored Green integral in `foofifoo`
are continuous on the strict future-time domain. -/
theorem continuous_anchored_green_truncation
    (z : GreensCDRP.NormalizedGreenFunction) (r : ℝ) (F : C(ℝ, ℝ)) (m : ℕ) :
    (∀ p : {q : ℝ × ℝ // r < q.1}, IntegrableOn
      (fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,p.1.1,p.1.2), p.2⟩ * Real.exp (F w))
      (Set.Icc (-(m : ℝ)) (m : ℝ))) ∧
    Continuous (fun p : {q : ℝ × ℝ // r < q.1} =>
      ∫ w in Set.Icc (-(m : ℝ)) (m : ℝ),
        GreensCDRP.sheGreen z 1 ⟨(r,w,p.1.1,p.1.2), p.2⟩ * Real.exp (F w)) := by
  -- The endpoint domain is open, hence locally compact.
  let : LocallyCompactSpace {q : ℝ × ℝ // r < q.1} :=
    (isOpen_lt continuous_const continuous_fst).locallyCompactSpace
  -- Joint Green and profile continuity permits integration on a compact interval.
  have hjoint : Continuous (fun q : {q : ℝ × ℝ // r < q.1} × ℝ =>
      GreensCDRP.sheGreen z 1 ⟨(r,q.2,q.1.1.1,q.1.1.2), q.1.2⟩ * Real.exp (F q.2)) := by
    apply Continuous.mul
    · exact (GreensCDRP.sheGreen z 1).continuous.comp (by fun_prop)
    · exact Real.continuous_exp.comp (F.continuous.comp continuous_snd)
  refine ⟨?_, continuous_parametric_integral_of_continuous hjoint isCompact_Icc⟩
  intro p
  exact ((hjoint.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc)

/-- The flank truncations in `foofifoo` converge uniformly on compact sets to
continuous dense cocycle masses, by `extended_dense_real_recovery_ae`. -/
theorem dense_flank_green_uniform_on_compact
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (c : ContinuousCocycle) (r : ℝ)
    (hrec : ∀ (t y : ℝ) (hrt : r < t),
      Integrable (signedRecoveryIntegrand z c r 0 r t y hrt) ∧
      (∫ w, signedRecoveryIntegrand z c r 0 r t y hrt w) =
        Real.exp (c ((r,0),(t,y))))
    (K : Set {q : ℝ × ℝ // r < q.1}) (hK : IsCompact K) :
    (∀ p : {q : ℝ × ℝ // r < q.1},
      Integrable (fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,p.1.1,p.1.2), p.2⟩ *
        Real.exp (c ((r,0),(r,w))))) ∧
    (∀ (p : {q : ℝ × ℝ // r < q.1}) (m : ℕ),
      IntegrableOn (fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,p.1.1,p.1.2), p.2⟩ *
        Real.exp (c ((r,0),(r,w)))) (Set.Icc (-(m : ℝ)) (m : ℝ))) ∧
    TendstoUniformlyOn
      (fun (m : ℕ) (p : {q : ℝ × ℝ // r < q.1}) =>
        ∫ w in Set.Icc (-(m : ℝ)) (m : ℝ),
          GreensCDRP.sheGreen z 1 ⟨(r,w,p.1.1,p.1.2), p.2⟩ *
            Real.exp (c ((r,0),(r,w))))
      (fun p => Real.exp (c ((r,0),p.1))) atTop K := by
  let F : C(ℝ, ℝ) := ⟨fun w => c ((r,0),(r,w)),
    c.continuous.comp (by fun_prop)⟩
  refine ⟨fun p => (hrec p.1.1 p.1.2 p.2).1,
    fun p m => ((hrec p.1.1 p.1.2 p.2).1).integrableOn, ?_⟩
  let S : ℕ → Set ℝ := fun m => Set.Icc (-(m : ℝ)) (m : ℝ)
  have hSmono : Monotone S := by
    intro m n hmn
    apply Set.Icc_subset_Icc
    · exact neg_le_neg (Nat.cast_le.mpr hmn)
    · exact Nat.cast_le.mpr hmn
  have hSuniv : (⋃ m, S m) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro w
    obtain ⟨n, hn⟩ := exists_nat_gt |w|
    apply Set.mem_iUnion.mpr
    refine ⟨n, ?_⟩
    change -(n : ℝ) ≤ w ∧ w ≤ n
    have hw := abs_le.mp (le_of_lt hn)
    exact hw
  -- The compact truncations are continuous, and their target is continuous.
  apply Monotone.tendstoUniformlyOn_of_forall_tendsto hK
  · intro m
    exact (continuous_anchored_green_truncation z r F m).2.continuousOn
  · intro p hp m n hmn
    have hi := (hrec p.1.1 p.1.2 p.2).1
    apply setIntegral_mono_set hi.integrableOn
    · filter_upwards with w
      change 0 ≤ GreensCDRP.heat (p.1.1-r) (p.1.2-w) *
        z (⟨(r,w,p.1.1,p.1.2), p.2.le⟩, 1) * _
      exact mul_nonneg (mul_nonneg
        (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr p.2) _).le (hz _).le)
        (Real.exp_pos _).le
    · exact Filter.Eventually.of_forall (hSmono hmn)
  · exact ((Real.continuous_exp.comp (c.continuous.comp (by fun_prop))).continuousOn)
  · intro p hp
    -- Increasing compact intervals exhaust the line; dense recovery identifies the mass.
    have hi := (hrec p.1.1 p.1.2 p.2).1
    have ht := tendsto_setIntegral_of_monotone (fun m => measurableSet_Icc) hSmono
      (show IntegrableOn (signedRecoveryIntegrand z c r 0 r p.1.1 p.1.2 p.2)
        (⋃ m, S m) from hi.integrableOn)
    rw [hSuniv, Measure.restrict_univ, (hrec p.1.1 p.1.2 p.2).2] at ht
    exact ht

/-- The spatial profile in `foofifoo` is bounded by either dense flank after
the endpoint orientation is taken into account. -/
theorem dense_signed_profile_flank (D : Set ℝ) (hdense : Dense D)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (x y z : ℝ × ℝ),
      c mu (x,y) + c mu (y,z) = c mu (x,z))
    (horder : ∀ t x y : ℝ, x ≤ y →
      Monotone (fun mu => c mu ((t,x),(t,y))))
    (r lam : ℝ) (sig : BusemannSign) (F : C(ℝ, ℝ)) (hpin : F 0 = 0)
    (hF : ∀ w, dense_signed_limit D c lam sig ((r,0),(r,w)) (F w - F 0))
    (a b : DenseSlopeIndex D) (ha : (a : ℝ) < lam) (hb : lam < (b : ℝ)) (w : ℝ) :
    F w ≤ max (c a ((r,0),(r,w))) (c b ((r,0),(r,w))) := by
  -- Pass the dense flank inequality through the nontrivial side filter.
  cases sig with
  | minus =>
    let l := comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[<] lam)
    let _ : l.NeBot := dense_slope_left_neBot D hdense lam
    have hlim : Tendsto (fun mu => c mu ((r,0),(r,w))) l (𝓝 (F w)) := by
      simpa only [dense_signed_limit, hpin, sub_zero] using hF w
    apply le_of_tendsto hlim
    filter_upwards [Filter.preimage_mem_comap (Ioo_mem_nhdsLT ha)] with mu hmu
    apply dense_pinned_increment_flank D c hadd horder r w a b mu
    · exact le_of_lt hmu.1
    · change (mu : ℝ) ≤ (b : ℝ)
      exact le_of_lt (lt_trans hmu.2 hb)
  | plus =>
    let l := comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[>] lam)
    let _ : l.NeBot := dense_slope_right_neBot D hdense lam
    have hlim : Tendsto (fun mu => c mu ((r,0),(r,w))) l (𝓝 (F w)) := by
      simpa only [dense_signed_limit, hpin, sub_zero] using hF w
    apply le_of_tendsto hlim
    filter_upwards [Filter.preimage_mem_comap (Ioo_mem_nhdsGT hb)] with mu hmu
    apply dense_pinned_increment_flank D c hadd horder r w a b mu
    · change (a : ℝ) ≤ (mu : ℝ)
      exact le_of_lt (lt_trans ha hmu.1)
    · exact le_of_lt hmu.2

-- Compare truncation errors by integrating the pointwise flank domination.
private theorem integral_tail_le_flanks (f a b : ℝ → ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) (hf : Integrable f) (ha : Integrable a) (hb : Integrable b)
    (hfn : ∀ w, 0 ≤ f w) (hbound : ∀ w, f w ≤ a w + b w) :
    0 ≤ (∫ w, f w) - (∫ w in s, f w) ∧
    (∫ w, f w) - (∫ w in s, f w) ≤
      ((∫ w, a w) - (∫ w in s, a w)) +
      ((∫ w, b w) - (∫ w in s, b w)) := by
  -- Rewrite each full-minus-truncated mass as the complement integral.
  rw [← setIntegral_compl hs hf, ← setIntegral_compl hs ha, ← setIntegral_compl hs hb]
  -- Compare nonnegative integrands on the complement.
  constructor
  · exact integral_nonneg_of_ae (Filter.Eventually.of_forall hfn)
  · rw [← integral_add ha.integrableOn hb.integrableOn]
    exact integral_mono_ae hf.integrableOn (ha.add hb).integrableOn
      (Filter.Eventually.of_forall hbound)

/-- The signed anchored truncations in `foofifoo` converge uniformly on compact
future-time sets, using the dense flank masses of `dense_flank_green_uniform_on_compact`. -/
theorem dense_signed_green_uniform_on_compact (D : Set ℝ) (hdense : Dense D)
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (x y z : ℝ × ℝ),
      c mu (x,y) + c mu (y,z) = c mu (x,z))
    (horder : ∀ t x y : ℝ, x ≤ y → Monotone (fun mu => c mu ((t,x),(t,y))))
    (hrec : ∀ (mu : DenseSlopeIndex D) (r t y : ℝ) (hrt : r < t),
      Integrable (signedRecoveryIntegrand z (c mu) r 0 r t y hrt) ∧
      (∫ w, signedRecoveryIntegrand z (c mu) r 0 r t y hrt w) =
        Real.exp (c mu ((r,0),(t,y))))
    (r lam : ℝ) (sig : BusemannSign) (F : C(ℝ, ℝ)) (hpin : F 0 = 0)
    (hF : ∀ w, dense_signed_limit D c lam sig ((r,0),(r,w)) (F w - F 0))
    (K : Set {q : ℝ × ℝ // r < q.1}) (hK : IsCompact K) :
    (∀ p : {q : ℝ × ℝ // r < q.1}, Integrable
      (fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,p.1.1,p.1.2), p.2⟩ * Real.exp (F w))) ∧
    (∀ (p : {q : ℝ × ℝ // r < q.1}) (m : ℕ), IntegrableOn
      (fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,p.1.1,p.1.2), p.2⟩ * Real.exp (F w))
      (Set.Icc (-(m : ℝ)) (m : ℝ))) ∧
    TendstoUniformlyOn
      (fun (m : ℕ) (p : {q : ℝ × ℝ // r < q.1}) =>
        ∫ w in Set.Icc (-(m : ℝ)) (m : ℝ),
          GreensCDRP.sheGreen z 1 ⟨(r,w,p.1.1,p.1.2), p.2⟩ * Real.exp (F w))
      (fun p => ∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,p.1.1,p.1.2), p.2⟩ * Real.exp (F w))
      atTop K := by
  -- Anchored recovery gives full and truncated integrability.
  have hint (p : {q : ℝ × ℝ // r < q.1}) :=
    (dense_signed_anchored_green_limit D hdense z hz c hadd horder hrec
      r p.1.1 p.1.2 lam p.2 sig F hpin hF).1
  refine ⟨hint, fun p m => (hint p).integrableOn, ?_⟩
  -- The two strict dense flanks have uniformly vanishing tails on K.
  obtain ⟨a, haD, ha⟩ := hdense.exists_between (sub_lt_self lam zero_lt_one)
  obtain ⟨b, hbD, hb⟩ := hdense.exists_between (lt_add_one lam)
  let aD : DenseSlopeIndex D := ⟨a, haD⟩
  let bD : DenseSlopeIndex D := ⟨b, hbD⟩
  have hA := (dense_flank_green_uniform_on_compact z hz (c aD) r (hrec aD r) K hK).2.2
  have hB := (dense_flank_green_uniform_on_compact z hz (c bD) r (hrec bD r) K hK).2.2
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hA) (ε / 2) hhalf,
    (Metric.tendstoUniformlyOn_iff.mp hB) (ε / 2) hhalf] with m hmA hmB p hp
  let g : ℝ → ℝ := fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,p.1.1,p.1.2), p.2⟩ * Real.exp (F w)
  let A : ℝ → ℝ := signedRecoveryIntegrand z (c aD) r 0 r p.1.1 p.1.2 p.2
  let B : ℝ → ℝ := signedRecoveryIntegrand z (c bD) r 0 r p.1.1 p.1.2 p.2
  have hg : Integrable g := (dense_signed_anchored_green_limit D hdense z hz c hadd horder hrec
    r p.1.1 p.1.2 lam p.2 sig F hpin hF).1
  have hAint : Integrable A := (hrec aD r p.1.1 p.1.2 p.2).1
  have hBint : Integrable B := (hrec bD r p.1.1 p.1.2 p.2).1
  have hk (w : ℝ) : 0 ≤ GreensCDRP.sheGreen z 1 ⟨(r,w,p.1.1,p.1.2), p.2⟩ := by
    change 0 ≤ GreensCDRP.heat (p.1.1-r) (p.1.2-w) * z (⟨(r,w,p.1.1,p.1.2), p.2.le⟩, 1)
    exact mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr p.2) _).le (hz _).le
  have hbound (w : ℝ) : g w ≤ A w + B w := by
    have hf := dense_signed_profile_flank D hdense c hadd horder r lam sig F hpin hF aD bD ha.2 hb.1 w
    have hexp : Real.exp (F w) ≤ Real.exp (c aD ((r,0),(r,w))) + Real.exp (c bD ((r,0),(r,w))) := by
      apply le_trans (Real.exp_le_exp.mpr hf)
      rcases le_total (c aD ((r,0),(r,w))) (c bD ((r,0),(r,w))) with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
    dsimp only [g, A, B, signedRecoveryIntegrand]
    nlinarith only [mul_nonneg (hk w) (sub_nonneg.mpr hexp)]
  -- Integral splitting bounds the signed tail by the sum of flank tails.
  have he := integral_tail_le_flanks g A B (Set.Icc (-(m : ℝ)) (m : ℝ))
    measurableSet_Icc hg hAint hBint (fun w => mul_nonneg (hk w) (Real.exp_pos _).le) hbound
  have hma := hmA p hp
  have hmb := hmB p hp
  rw [Real.dist_eq] at hma hmb ⊢
  change |(∫ w, g w) - (∫ w in Set.Icc (-(m : ℝ)) (m : ℝ), g w)| < ε
  have ha' : (∫ w, A w) - (∫ w in Set.Icc (-(m : ℝ)) (m : ℝ), A w) < ε / 2 := by
    rw [(hrec aD r p.1.1 p.1.2 p.2).2]
    exact lt_of_le_of_lt (le_abs_self _) hma
  have hb' : (∫ w, B w) - (∫ w in Set.Icc (-(m : ℝ)) (m : ℝ), B w) < ε / 2 := by
    rw [(hrec bD r p.1.1 p.1.2 p.2).2]
    exact lt_of_le_of_lt (le_abs_self _) hmb
  rw [abs_of_nonneg he.1]
  linarith only [he.2, ha', hb']

/-- The full anchored Green mass in `foofifoo` is continuous on the strict
future-time domain, by `dense_signed_green_uniform_on_compact`. -/
theorem continuous_dense_signed_anchored_green (D : Set ℝ) (hdense : Dense D)
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (x y z : ℝ × ℝ),
      c mu (x,y) + c mu (y,z) = c mu (x,z))
    (horder : ∀ t x y : ℝ, x ≤ y → Monotone (fun mu => c mu ((t,x),(t,y))))
    (hrec : ∀ (mu : DenseSlopeIndex D) (r t y : ℝ) (hrt : r < t),
      Integrable (signedRecoveryIntegrand z (c mu) r 0 r t y hrt) ∧
      (∫ w, signedRecoveryIntegrand z (c mu) r 0 r t y hrt w) =
        Real.exp (c mu ((r,0),(t,y))))
    (r lam : ℝ) (sig : BusemannSign) (F : C(ℝ, ℝ)) (hpin : F 0 = 0)
    (hF : ∀ w, dense_signed_limit D c lam sig ((r,0),(r,w)) (F w - F 0)) :
    (∀ p : {q : ℝ × ℝ // r < q.1}, Integrable
      (fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,p.1.1,p.1.2), p.2⟩ * Real.exp (F w))) ∧
    Continuous (fun p : {q : ℝ × ℝ // r < q.1} =>
      ∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,p.1.1,p.1.2), p.2⟩ * Real.exp (F w)) := by
  -- Anchored recovery gives integrability at every endpoint.
  refine ⟨fun p => (dense_signed_anchored_green_limit D hdense z hz c hadd horder hrec
    r p.1.1 p.1.2 lam p.2 sig F hpin hF).1, ?_⟩
  -- Each endpoint has a compact neighborhood in the open future-time domain.
  let : LocallyCompactSpace {q : ℝ × ℝ // r < q.1} :=
    (isOpen_lt continuous_const continuous_fst).locallyCompactSpace
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨K, hK, hpK⟩ := exists_compact_mem_nhds p
  -- The uniform limit of continuous truncations is continuous on that neighborhood.
  have hu := dense_signed_green_uniform_on_compact D hdense z hz c hadd horder hrec
    r lam sig F hpin hF K hK
  have hc := hu.2.2.continuousOn (Filter.Eventually.of_forall
    (fun m => (continuous_anchored_green_truncation z r F m).2.continuousOn)).frequently
  exact hc.continuousAt hpK

/-- The signed limits in `foofifoo` assemble into a continuous additive
cocycle, using `continuous_dense_signed_anchored_green` at a common reference. -/
theorem exists_dense_signed_continuous_cocycle (D : Set ℝ) (hdense : Dense D)
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (x y z : ℝ × ℝ),
      c mu (x,y) + c mu (y,z) = c mu (x,z))
    (horder : ∀ t x y : ℝ, x ≤ y → Monotone (fun mu => c mu ((t,x),(t,y))))
    (hrec : ∀ (mu : DenseSlopeIndex D) (r t y : ℝ) (hrt : r < t),
      Integrable (signedRecoveryIntegrand z (c mu) r 0 r t y hrt) ∧
      (∫ w, signedRecoveryIntegrand z (c mu) r 0 r t y hrt w) =
        Real.exp (c mu ((r,0),(t,y))))
    (lam : ℝ) (sig : BusemannSign) (F : ℝ → C(ℝ, ℝ))
    (hpin : ∀ r, F r 0 = 0)
    (hF : ∀ r x y, dense_signed_limit D c lam sig ((r,x),(r,y)) (F r y - F r x)) :
    ∃ b : ContinuousCocycle,
      (∀ q, dense_signed_limit D c lam sig q (b q)) ∧
      ∀ x y z, b (x,y) + b (y,z) = b (x,z) := by
  classical
  -- A reference time below both endpoints supplies every literal limit.
  have hex (q : (ℝ × ℝ) × (ℝ × ℝ)) : ∃ v, dense_signed_limit D c lam sig q v := by
    let r := min q.1.1 q.2.1 - 1
    have hrs : r < q.1.1 := by dsimp [r]; linarith [min_le_left q.1.1 q.2.1]
    have hrt : r < q.2.1 := by dsimp [r]; linarith [min_le_right q.1.1 q.2.1]
    exact ⟨_, (dense_signed_green_reference D hdense z hz c hadd horder hrec
      r q.1.1 q.2.1 q.1.2 q.2.2 lam hrs hrt sig (F r) (hpin r) (hF r 0)).2.2.2.2⟩
  choose V hV using hex
  have hunique (q : (ℝ × ℝ) × (ℝ × ℝ)) (v : ℝ)
      (hv : dense_signed_limit D c lam sig q v) : V q = v := by
    cases sig with
    | minus =>
      let _ := dense_slope_left_neBot D hdense lam
      exact tendsto_nhds_unique (hV q) hv
    | plus =>
      let _ := dense_slope_right_neBot D hdense lam
      exact tendsto_nhds_unique (hV q) hv
  -- Locally use one earlier reference time and the continuous logarithmic mass.
  have hcont : Continuous V := by
    apply continuous_iff_continuousAt.mpr
    intro q
    let r := min q.1.1 q.2.1 - 1
    have hrs : r < q.1.1 := by dsimp [r]; linarith [min_le_left q.1.1 q.2.1]
    have hrt : r < q.2.1 := by dsimp [r]; linarith [min_le_right q.1.1 q.2.1]
    let U : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | r < p.1.1 ∧ r < p.2.1}
    have hU : IsOpen U := (isOpen_lt continuous_const (continuous_fst.fst)).inter
      (isOpen_lt continuous_const (continuous_snd.fst))
    have hqU : q ∈ U := ⟨hrs, hrt⟩
    let H : {p : ℝ × ℝ // r < p.1} → ℝ := fun p =>
      ∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,p.1.1,p.1.2), p.2⟩ * Real.exp (F r w)
    have hH : Continuous H := (continuous_dense_signed_anchored_green D hdense z hz c hadd horder hrec
      r lam sig (F r) (hpin r) (hF r 0)).2
    have hHpos (p : {p : ℝ × ℝ // r < p.1}) : 0 < H p :=
      (dense_signed_anchored_green_limit D hdense z hz c hadd horder hrec
        r p.1.1 p.1.2 lam p.2 sig (F r) (hpin r) (hF r 0)).2.1
    have hlog : Continuous (fun p => Real.log (H p)) :=
      hH.log (fun p => ne_of_gt (hHpos p))
    let left : U → {p : ℝ × ℝ // r < p.1} := fun p => ⟨p.1.1, p.2.1⟩
    let right : U → {p : ℝ × ℝ // r < p.1} := fun p => ⟨p.1.2, p.2.2⟩
    have hl : Continuous left := by fun_prop
    have hr : Continuous right := by fun_prop
    have hlocal : Continuous (fun p : U => Real.log (H (right p)) - Real.log (H (left p))) :=
      (hlog.comp hr).sub (hlog.comp hl)
    have heq (p : U) : V p.1 = Real.log (H (right p)) - Real.log (H (left p)) := by
      apply hunique
      exact (dense_signed_green_reference D hdense z hz c hadd horder hrec
        r p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2 lam p.2.1 p.2.2 sig (F r) (hpin r) (hF r 0)).2.2.2.2
    have hdom : Continuous (fun p : U => V p.1) := by
      apply hlocal.congr
      intro p
      exact (heq p).symm
    exact ((continuousOn_iff_continuous_domRestrict.mpr hdom).continuousAt (hU.mem_nhds hqU))
  refine ⟨⟨V, hcont⟩, hV, ?_⟩
  intro x y z
  -- Add limits on the same nontrivial side filter and use dense additivity.
  change V (x,y) + V (y,z) = V (x,z)
  symm
  apply hunique
  cases sig with
  | minus =>
    have h := (hV (x,y)).add (hV (y,z))
    apply h.congr'
    filter_upwards with mu
    exact hadd mu x y z
  | plus =>
    have h := (hV (x,y)).add (hV (y,z))
    apply h.congr'
    filter_upwards with mu
    exact hadd mu x y z

end KPZErgodicity

end
