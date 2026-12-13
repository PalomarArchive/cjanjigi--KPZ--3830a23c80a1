module

public import KPZErgodicity.Main.Busemann.DenseSignedTimeExtension
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.IsSignedTimeExtension

@[expose] public section

namespace KPZErgodicity

open Filter MeasureTheory
open scoped Topology

/-- The continuous signed cocycle in `foofifoo`, `b:def2`, and `NEBus2hat`
has the literal dense limits, spatial profiles, and all real recovery clauses. -/
theorem exists_dense_signed_time_recovery (D : Set ℝ) (hdense : Dense D)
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
      (∀ x y z, b (x,y) + b (y,z) = b (x,z)) ∧
      (∀ x, b (x,x) = 0) ∧
      (∀ x y, b (x,y) = -b (y,x)) ∧
      (∀ r x y, b ((r,x),(r,y)) = F r y - F r x) ∧
      (∀ r s t x y (hrs : r < s) (hrt : r < t),
        b ((s,x),(t,y)) =
          Real.log (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩ * Real.exp (F r w)) -
          Real.log (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,s,x), hrs⟩ * Real.exp (F r w))) ∧
      (∀ r s x t y (hrt : r < t),
        let g := signedRecoveryIntegrand z b s x r t y hrt
        Integrable g ∧ 0 < ∫ w, g w ∧
          Real.exp (b ((s,x),(t,y))) = ∫ w, g w ∧
          b ((s,x),(t,y)) = Real.log (∫ w, g w)) ∧
      (∀ s x t y (hst : s < t), is_signed_time_extension z b s x t y hst) ∧
      (∀ r a s x t y (hrs : r < s) (hrt : r < t),
        let gs := signedRecoveryIntegrand z b r a r s x hrs
        let gt := signedRecoveryIntegrand z b r a r t y hrt
        Integrable gs ∧ 0 < ∫ w, gs w ∧ Integrable gt ∧ 0 < ∫ w, gt w ∧
          b ((s,x),(t,y)) = Real.log (∫ w, gt w) - Real.log (∫ w, gs w)) := by
  classical
  obtain ⟨b, hb, hba⟩ := exists_dense_signed_continuous_cocycle D hdense z hz c hadd horder hrec
    lam sig F hpin hF
  -- Uniqueness on the literal nontrivial side filters identifies all limits.
  have hunique (q : (ℝ × ℝ) × (ℝ × ℝ)) (v : ℝ)
      (hv : dense_signed_limit D c lam sig q v) : b q = v := by
    cases sig with
    | minus =>
      let _ := dense_slope_left_neBot D hdense lam
      exact tendsto_nhds_unique (hb q) hv
    | plus =>
      let _ := dense_slope_right_neBot D hdense lam
      exact tendsto_nhds_unique (hb q) hv
  have hzero (p : ℝ × ℝ) : b (p,p) = 0 := by
    have h := hba p p p
    linarith only [h]
  have hreverse (p q : ℝ × ℝ) : b (p,q) = -b (q,p) := by
    have h := hba p q p
    rw [hzero] at h
    linarith only [h]
  have hspatial (r x y : ℝ) : b ((r,x),(r,y)) = F r y - F r x :=
    hunique _ _ (hF r x y)
  have href (r s t x y : ℝ) (hrs : r < s) (hrt : r < t) :
      b ((s,x),(t,y)) =
        Real.log (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩ * Real.exp (F r w)) -
        Real.log (∫ w, GreensCDRP.sheGreen z 1 ⟨(r,w,s,x), hrs⟩ * Real.exp (F r w)) :=
    hunique _ _ (dense_signed_green_reference D hdense z hz c hadd horder hrec
      r s t x y lam hrs hrt sig (F r) (hpin r) (hF r 0)).2.2.2.2
  -- Factor the arbitrary start increment through the pinned spatial profile.
  have hfull (r s x t y : ℝ) (hrt : r < t) :
      let g := signedRecoveryIntegrand z b s x r t y hrt
      Integrable g ∧ 0 < ∫ w, g w ∧
        Real.exp (b ((s,x),(t,y))) = ∫ w, g w ∧
        b ((s,x),(t,y)) = Real.log (∫ w, g w) := by
    let f : ℝ → ℝ := fun w => GreensCDRP.sheGreen z 1 ⟨(r,w,t,y), hrt⟩ * Real.exp (F r w)
    let k := Real.exp (b ((s,x),(r,0)))
    have hf := dense_signed_anchored_green_limit D hdense z hz c hadd horder hrec
      r t y lam hrt sig (F r) (hpin r) (hF r 0)
    have hanchor : b ((r,0),(t,y)) = Real.log (∫ w, f w) := hunique _ _ hf.2.2
    have hfactor (w : ℝ) : signedRecoveryIntegrand z b s x r t y hrt w = k * f w := by
      have h := hba (s,x) (r,0) (r,w)
      rw [hspatial r 0 w, hpin r, sub_zero] at h
      simp only [signedRecoveryIntegrand, k, f, ← h, Real.exp_add]
      ring
    have hg : Integrable (signedRecoveryIntegrand z b s x r t y hrt) := by
      rw [show signedRecoveryIntegrand z b s x r t y hrt = (fun w => k * f w) from funext hfactor]
      exact hf.1.const_mul k
    have hint : (∫ w, signedRecoveryIntegrand z b s x r t y hrt w) = k * ∫ w, f w := by
      simp only [hfactor, integral_const_mul]
    have hmass : 0 < ∫ w, signedRecoveryIntegrand z b s x r t y hrt w := by
      rw [hint]
      exact mul_pos (Real.exp_pos _) hf.2.1
    have hexp : Real.exp (b ((s,x),(t,y))) = ∫ w, signedRecoveryIntegrand z b s x r t y hrt w := by
      rw [hint, ← Real.exp_log hf.2.1, ← hanchor, ← Real.exp_add, hba]
    refine ⟨hg, hmass, hexp, ?_⟩
    rw [← hexp, Real.log_exp]
  refine ⟨b, hb, hba, hzero, hreverse, hspatial, href, hfull, ?_, ?_⟩
  · -- The complementary half-lines split the full signed recovery mass.
    intro s x t y hst
    have h := hfull s s x t y hst
    let g := signedRecoveryIntegrand z b s x s t y hst
    have hsplit : (∫ w in Set.Iic x, g w) + (∫ w in Set.Ioi x, g w) = ∫ w, g w := by
      simpa only [Set.compl_Iic] using integral_add_compl measurableSet_Iic h.1
    change Integrable g ∧ 0 < ∫ w, g w ∧ IntegrableOn g (Set.Iic x) ∧
      IntegrableOn g (Set.Ioi x) ∧ 0 < (∫ w in Set.Iic x, g w) + ∫ w in Set.Ioi x, g w ∧
      b ((s,x),(t,y)) = Real.log (∫ w, g w) ∧
      b ((s,x),(t,y)) = Real.log ((∫ w in Set.Iic x, g w) + ∫ w in Set.Ioi x, g w)
    exact ⟨h.1, h.2.1, h.1.integrableOn, h.1.integrableOn, hsplit ▸ h.2.1,
      h.2.2.2, hsplit ▸ h.2.2.2⟩
  · -- The two full recovery identities give the ratio through any earlier cut.
    intro r a s x t y hrs hrt
    have hs := hfull r r a s x hrs
    have ht := hfull r r a t y hrt
    refine ⟨hs.1, hs.2.1, ht.1, ht.2.1, ?_⟩
    rw [← hs.2.2.2, ← ht.2.2.2]
    have h := hba (r,a) (s,x) (t,y)
    linarith only [h]

end KPZErgodicity

end
