module

public import KPZErgodicity.Main.GreenReconstruction.SignedSpatialMonotonicity
public import KPZErgodicity.Main.GreenReconstruction.ReconstructionAdditivity
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.SignedRecoveryIntegrand
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenPositive
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

-- Choose strict approximations on the requested side and discard a finite prefix.
private theorem recovery_signed_sequence
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
    (hl : ∀ q, dense_signed_limit rationalBusemannSlopes
      (fun mu => b mu.1 .minus) lam sig q (b lam sig q))
    (L U : ℚ) (hL : (L : ℝ) < lam) (hU : lam < (U : ℝ)) :
    ∃ p : ℕ → ℚ, (∀ n, (L : ℝ) < p n ∧ (p n : ℝ) < U) ∧
      ∀ q, Tendsto (fun n => b (p n : ℝ) .minus q) atTop (𝓝 (b lam sig q)) := by
  obtain ⟨u, hs, ht⟩ : ∃ u : ℕ → ℚ,
      (∀ n, match sig with
        | .minus => (u n : ℝ) < lam
        | .plus => lam < (u n : ℝ)) ∧
      Tendsto (fun n => (u n : ℝ)) atTop (𝓝 lam) := by
    cases sig with
    | minus =>
      obtain ⟨u, _, hs, ht⟩ := Real.exists_seq_rat_strictMono_tendsto lam
      exact ⟨u, hs, ht⟩
    | plus =>
      obtain ⟨u, _, hs, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto lam
      exact ⟨u, hs, ht⟩
  have hflanks : ∀ᶠ n in atTop, (L : ℝ) < u n ∧ (u n : ℝ) < U :=
    (ht.eventually_const_lt hL).and (ht.eventually_lt_const hU)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hflanks
  let p : ℕ → ℚ := fun n => u (n + N)
  have hpt : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 lam) :=
    ht.comp (tendsto_add_atTop_nat N)
  let pD : ℕ → DenseSlopeIndex rationalBusemannSlopes :=
    fun n => ⟨(p n : ℝ), ⟨p n, rfl⟩⟩
  refine ⟨p, fun n => hN (n + N) (Nat.le_add_left N n), ?_⟩
  intro q
  -- The two signs use their literal left and right dense signed limits.
  cases sig with
  | minus =>
    have hside : ∀ n, (p n : ℝ) < lam := fun n => hs (n + N)
    have hD : Tendsto pD atTop
        (comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
          (𝓝[<] lam)) :=
      tendsto_comap_iff.mpr
        (tendsto_nhdsWithin_iff.mpr ⟨hpt, Eventually.of_forall hside⟩)
    exact (hl q).comp hD
  | plus =>
    have hside : ∀ n, lam < (p n : ℝ) := fun n => hs (n + N)
    have hD : Tendsto pD atTop
        (comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
          (𝓝[>] lam)) :=
      tendsto_comap_iff.mpr
        (tendsto_nhdsWithin_iff.mpr ⟨hpt, Eventually.of_forall hside⟩)
    exact (hl q).comp hD

/-- Deterministic rational-minus to real signed recovery, run
`KM-PROVE-RECOVERY-SIGNED`. The common-event inputs have exactly the forms of
`original_noise_busemann_additivity`,
`original_noise_busemann_spatial_slope_monotonicity` and the literal
`dense_signed_limit` in `is_original_noise_busemann`. Rational recovery is an
explicit internal input to be discharged when assembling the actual-field event. -/
theorem original_recovery_signed_of_rational
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (hz : green_positive z)
    (ha : ∀ (lam : ℝ) (sig : BusemannSign) (r x s y t v : ℝ),
      b lam sig ((r,x),(s,y)) + b lam sig ((s,y),(t,v)) =
        b lam sig ((r,x),(t,v)))
    (hm : ∀ t x y mu lam : ℝ, x < y → mu < lam →
      b mu .minus ((t,x),(t,y)) ≤ b mu .plus ((t,x),(t,y)) ∧
      b mu .plus ((t,x),(t,y)) ≤ b lam .minus ((t,x),(t,y)) ∧
      b lam .minus ((t,x),(t,y)) ≤ b lam .plus ((t,x),(t,y)) ∧
      b mu .plus ((t,y),(t,x)) ≤ b mu .minus ((t,y),(t,x)) ∧
      b lam .minus ((t,y),(t,x)) ≤ b mu .plus ((t,y),(t,x)) ∧
      b lam .plus ((t,y),(t,x)) ≤ b lam .minus ((t,y),(t,x)))
    (hl : ∀ (lam : ℝ) (sig : BusemannSign) q,
      dense_signed_limit rationalBusemannSlopes
        (fun mu => b mu.1 .minus) lam sig q (b lam sig q))
    (hr : ∀ (p : ℚ) (r t s x y : ℝ) (hrt : r < t),
      Integrable (signedRecoveryIntegrand z (b (p : ℝ) .minus) s x r t y hrt) ∧
        (∫ w, signedRecoveryIntegrand z (b (p : ℝ) .minus) s x r t y hrt w) =
          Real.exp (b (p : ℝ) .minus ((s,x),(t,y))))
    (lam : ℝ) (sig : BusemannSign) (r t s x y : ℝ) (hrt : r < t) :
    Integrable (signedRecoveryIntegrand z (b lam sig) s x r t y hrt) ∧
      0 < (∫ w, signedRecoveryIntegrand z (b lam sig) s x r t y hrt w) ∧
      (∫ w, signedRecoveryIntegrand z (b lam sig) s x r t y hrt w) =
        Real.exp (b lam sig ((s,x),(t,y))) := by
  -- Fix rational flanks; every approximant lies strictly between them.
  obtain ⟨L, hL⟩ := exists_rat_lt lam
  obtain ⟨U, hU⟩ := exists_rat_gt lam
  obtain ⟨p, hp, hlim⟩ := recovery_signed_sequence b lam sig (hl lam sig) L U hL hU
  let K : ℝ → ℝ := fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩
  let F : ℕ → ℝ → ℝ := fun n =>
    signedRecoveryIntegrand z (b (p n : ℝ) .minus) s x r t y hrt
  let f : ℝ → ℝ := signedRecoveryIntegrand z (b lam sig) s x r t y hrt
  have hK : Continuous K := (GreensCDRP.sheGreen z 1).continuous.comp
    (show Continuous (fun w : ℝ => (⟨(r,w,t,y), hrt⟩ :
      GreensCDRP.strictTimeOrderedQuadruples)) from by fun_prop)
  have hKpos (w : ℝ) : 0 ≤ K w := by
    change 0 ≤ GreensCDRP.heat (t-r) (y-w) * z (⟨(r,w,t,y), hrt.le⟩, 1)
    have hd : 0 < t-r := sub_pos.mpr hrt
    have hh : 0 ≤ GreensCDRP.heat (t-r) (y-w) := by
      rw [GreensCDRP.heat, Set.indicator_of_mem
        (show t-r ∈ Set.Ioi (0 : ℝ) from hd), mul_one]
      positivity
    exact mul_nonneg hh (hz _).le
  -- Continuity establishes measurability for every actual integrand.
  have hcont (c : ContinuousCocycle) :
      Continuous (signedRecoveryIntegrand z c s x r t y hrt) :=
    hK.mul (Real.continuous_exp.comp (c.continuous.comp (by fun_prop)))
  have hnonneg (c : ContinuousCocycle) (w : ℝ) :
      0 ≤ signedRecoveryIntegrand z c s x r t y hrt w :=
    mul_nonneg (hKpos w) (Real.exp_pos _).le
  have hpoint (w : ℝ) : Tendsto (fun n => F n w) atTop (𝓝 (f w)) :=
    tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
      (hlim ((s,x),(r,w))))
  -- Additivity gives zero diagonal values and reverses spatial increments.
  have hzero (a : ℝ) (v : ℝ) : b a .minus ((r,v),(r,v)) = 0 := by
    have h := ha a .minus r v r v r v
    linarith only [h]
  have hreverse (a v w : ℝ) :
      b a .minus ((r,v),(r,w)) = -b a .minus ((r,w),(r,v)) := by
    have h := ha a .minus r v r w r v
    rw [hzero] at h
    linarith only [h]
  have horder (a c v w : ℝ) (hac : a < c) (hvw : v < w) :
      b a .minus ((r,v),(r,w)) ≤ b c .minus ((r,v),(r,w)) :=
    (hm r v w a c hvw hac).1.trans (hm r v w a c hvw hac).2.1
  -- The convergent anchor sequence has one finite bound for all indices.
  obtain ⟨C, hC⟩ := (hlim ((s,x),(r,x))).bddAbove_range
  have hanchor (n : ℕ) : b (p n : ℝ) .minus ((s,x),(r,x)) ≤ C :=
    hC (Set.mem_range_self n)
  let fL := signedRecoveryIntegrand z (b (L : ℝ) .minus) s x r t y hrt
  let fU := signedRecoveryIntegrand z (b (U : ℝ) .minus) s x r t y hrt
  let cL := Real.exp (C - b (L : ℝ) .minus ((s,x),(r,x)))
  let cU := Real.exp (C - b (U : ℝ) .minus ((s,x),(r,x)))
  let majorant : ℝ → ℝ := fun w => cU * fU w + cL * fL w
  have hmajorant : Integrable majorant :=
    ((hr U r t s x y hrt).1.const_mul cU).add
      ((hr L r t s x y hrt).1.const_mul cL)
  -- Anchored domination uses the upper flank to the right and the lower to the left.
  have hbound (n : ℕ) (w : ℝ) : ‖F n w‖ ≤ majorant w := by
    rw [Real.norm_of_nonneg (hnonneg _ w)]
    have hflank (q : ℚ)
        (hq : b (p n : ℝ) .minus ((r,x),(r,w)) ≤ b (q : ℝ) .minus ((r,x),(r,w))) :
        F n w ≤ Real.exp (C - b (q : ℝ) .minus ((s,x),(r,x))) *
          signedRecoveryIntegrand z (b (q : ℝ) .minus) s x r t y hrt w := by
      have he : Real.exp (b (p n : ℝ) .minus ((s,x),(r,w))) ≤
          Real.exp (C - b (q : ℝ) .minus ((s,x),(r,x))) *
            Real.exp (b (q : ℝ) .minus ((s,x),(r,w))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hpadd := ha (p n : ℝ) .minus s x r x r w
        have hqadd := ha (q : ℝ) .minus s x r x r w
        linarith only [hanchor n, hq, hpadd, hqadd]
      have hmul := mul_le_mul_of_nonneg_left he (hKpos w)
      simpa only [F, K, signedRecoveryIntegrand, mul_left_comm] using hmul
    by_cases hxw : x ≤ w
    · have hsp : b (p n : ℝ) .minus ((r,x),(r,w)) ≤ b (U : ℝ) .minus ((r,x),(r,w)) := by
        rcases hxw.eq_or_lt with heq | hlt
        · subst w
          rw [hzero, hzero]
        · exact horder _ _ _ _ (hp n).2 hlt
      exact (hflank U hsp).trans (le_add_of_nonneg_right
        (mul_nonneg (Real.exp_pos _).le (hnonneg _ w)))
    · have hwx : w < x := lt_of_not_ge hxw
      have hsp : b (p n : ℝ) .minus ((r,x),(r,w)) ≤ b (L : ℝ) .minus ((r,x),(r,w)) := by
        rw [hreverse (p n : ℝ) x w, hreverse (L : ℝ) x w]
        exact neg_le_neg (horder _ _ _ _ (hp n).1 hwx)
      exact (hflank L hsp).trans (le_add_of_nonneg_left
        (mul_nonneg (Real.exp_pos _).le (hnonneg _ w)))
  -- The same majorant bounds the limit, so its integral is a genuine Bochner integral.
  have hint : Integrable f := hmajorant.mono' (hcont _).aestronglyMeasurable
    (Eventually.of_forall fun w => le_of_tendsto' (hpoint w).norm (fun n => hbound n w))
  -- Dominated convergence transfers the rational recovery identities to the signed limit.
  have hIntegral : Tendsto (fun n => ∫ w, F n w) atTop (𝓝 (∫ w, f w)) :=
    tendsto_integral_of_dominated_convergence majorant
      (fun n => (hcont _).aestronglyMeasurable) hmajorant
      (fun n => Eventually.of_forall (hbound n)) (Eventually.of_forall hpoint)
  have htarget := Real.continuous_exp.continuousAt.tendsto.comp (hlim ((s,x),(t,y)))
  have heq : (∫ w, f w) = Real.exp (b lam sig ((s,x),(t,y))) :=
    tendsto_nhds_unique hIntegral (htarget.congr' (Eventually.of_forall
      (fun n => (hr (p n) r t s x y hrt).2.symm)))
  exact ⟨hint, heq.symm ▸ Real.exp_pos _, heq⟩

end KPZErgodicity
end
