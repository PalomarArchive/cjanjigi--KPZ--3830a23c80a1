module

public import KPZErgodicity.Main.Busemann.OriginalRecoveryShort
public import Mathlib.MeasureTheory.Integral.Prod
import GreensCDRP.KMG.Provider.StrictTotalPositivity

@[expose] public section

open MeasureTheory Filter

namespace KPZErgodicity

-- Use the recovery equality to control the nonnegative product before Fubini.
private theorem recovery_compose_integrals
    (k f F K : ℝ → ℝ) (l : ℝ → ℝ → ℝ)
    (hk : Continuous k) (hf : Continuous f)
    (hl : Continuous (fun p : ℝ × ℝ => l p.2 p.1))
    (hkpos : ∀ v, 0 ≤ k v) (hfpos : ∀ w, 0 ≤ f w)
    (hlpos : ∀ w v, 0 ≤ l w v)
    (hinner : ∀ v, Integrable (fun w => l w v * f w) ∧
      (∫ w, l w v * f w) = F v)
    (houter : Integrable (fun v => k v * F v))
    (hck : ∀ w, Integrable (fun v => k v * l w v) ∧
      (∫ v, k v * l w v) = K w) :
    Integrable (fun w => K w * f w) ∧
      (∫ w, K w * f w) = ∫ v, k v * F v := by
  let H : ℝ × ℝ → ℝ := fun p => k p.1 * l p.2 p.1 * f p.2
  have hH : Continuous H := (hk.comp continuous_fst).mul hl |>.mul (hf.comp continuous_snd)
  have hHpos (v w : ℝ) : 0 ≤ H (v, w) :=
    mul_nonneg (mul_nonneg (hkpos v) (hlpos w v)) (hfpos w)
  have hslice (v : ℝ) : Integrable (fun w => H (v, w)) := by
    convert (hinner v).1.const_mul (k v) using 1
    ext w
    simp only [H]
    ring
  have hnorm : (fun v => ∫ w, ‖H (v, w)‖) = (fun v => k v * F v) := by
    funext v
    calc
      (∫ w, ‖H (v, w)‖) = ∫ w, k v * (l w v * f w) := by
        apply integral_congr_ae
        filter_upwards with w
        rw [Real.norm_of_nonneg (hHpos v w)]
        simp only [H]
        ring
      _ = k v * F v := by rw [integral_const_mul, (hinner v).2]
  have hprod : Integrable H ((volume : Measure ℝ).prod volume) :=
    (integrable_prod_iff hH.aestronglyMeasurable).2
      ⟨Eventually.of_forall hslice, by rw [hnorm]; exact houter⟩
  have hright : (fun w => ∫ v, H (v, w)) = (fun w => K w * f w) := by
    funext w
    change (∫ v, (k v * l w v) * f w) = K w * f w
    rw [integral_mul_const, (hck w).2]
  refine ⟨by rw [← hright]; exact hprod.integral_prod_right, ?_⟩
  rw [← hright, ← integral_integral_swap hprod]
  apply integral_congr_ae
  filter_upwards with v
  change (∫ w, k v * l w v * f w) = k v * F v
  calc
    (∫ w, k v * l w v * f w) = ∫ w, k v * (l w v * f w) := by
      apply integral_congr_ae
      filter_upwards with w
      ring
    _ = k v * F v := by rw [integral_const_mul, (hinner v).2]

-- Propagate a property from gaps below one through finite half-unit steps.
private theorem recovery_of_short_gaps (R : ℝ → ℝ → Prop)
    (hshort : ∀ r t, r < t → t - r < 1 → R r t)
    (hcompose : ∀ r d t, r < d → d < t → R r d → R d t → R r t) :
    ∀ r t, r < t → R r t := by
  have hbound (n : ℕ) : ∀ r t, r < t → t - r < (n : ℝ) / 2 → R r t := by
    induction n with
    | zero =>
        intro r t hrt hgap
        simp only [Nat.cast_zero, zero_div] at hgap
        linarith
    | succ n ih =>
        intro r t hrt hgap
        by_cases hsmall : t - r < 1
        · exact hshort r t hrt hsmall
        · let d := t - 1 / 2
          have hrd : r < d := by dsimp [d]; linarith
          have hdt : d < t := by dsimp [d]; linarith
          have hprev : d - r < (n : ℝ) / 2 := by
            dsimp [d]
            push_cast at hgap
            linarith
          exact hcompose r d t hrd hdt (ih r d hrd hprev)
            (hshort d t hdt (by dsimp [d]; linarith))
  intro r t hrt
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (t - r))
  apply hbound n r t hrt
  linarith

/-- Rational-minus recovery for arbitrary strictly ordered times, from
`original_busemann_rational_short_gap_recovery_ae` and
`green_chapman_kolmogorov_ae` (`main:Bus`, `cor:what->w`, `eq:buslimhat`). -/
theorem original_busemann_rational_recovery_ae
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      ∀ (lam : ℚ) (r t s x y : ℝ) (hrt : r < t),
        let g := signedRecoveryIntegrand (Z ω) (B ω (lam : ℝ) .minus) s x r t y hrt
        Integrable g ∧ 0 < ∫ w, g w ∧
        Real.exp (B ω (lam : ℝ) .minus ((s,x),(t,y))) = ∫ w, g w := by
  have hck := green_chapman_kolmogorov_ae HermiteSobolev.HDual P W hW Z hZ
  have hpos := GreensCDRP.Provider.greenFunction_strict_total_positivity_ae
    HermiteSobolev.HDual P W hW Z hZ
  have hshort := original_busemann_rational_short_gap_recovery_ae P W hW Z hZ B hB
  change ∀ᵐ ω ∂P.completion, _ at hshort ⊢
  rw [Measure.ae_completion] at hshort ⊢
  -- All field and recovery properties hold on the same completed-measure event.
  filter_upwards [hshort, hck, hpos] with ω hshort hck hpos
  intro lam r t s x y hrt
  let b := B ω (lam : ℝ) .minus
  have hp (a q u v : ℝ) (haq : a < q) :
      0 ≤ AppendixC.green (Z ω) a u q v haq := by
    have h := hpos 1 (by decide) a q haq 1 (fun _ => v) (fun _ => u)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
    change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
      AppendixC.green (Z ω) a u q v haq)) at h
    rw [Matrix.det_fin_one] at h
    exact h.le
  let R : ℝ → ℝ → Prop := fun a q => ∀ (haq : a < q) v,
    Integrable (signedRecoveryIntegrand (Z ω) b s x a q v haq) ∧
      Real.exp (b ((s,x),(q,v))) = ∫ w,
        signedRecoveryIntegrand (Z ω) b s x a q v haq w
  have hR : ∀ a q, a < q → R a q := by
    apply recovery_of_short_gaps R
    · intro a q haq hgap haq' v
      exact ⟨(hshort lam a q s x v haq' hgap).1,
        (hshort lam a q s x v haq' hgap).2.2⟩
    · intro a d q had hdq hleft hright haq v
      -- Recovery at d supplies the inner mass; recovery at q supplies the outer one.
      let k := fun z => AppendixC.green (Z ω) d z q v hdq
      let l := fun w z => AppendixC.green (Z ω) a w d z had
      let f := fun w => Real.exp (b ((s,x),(a,w)))
      let F := fun z => Real.exp (b ((s,x),(d,z)))
      let K := fun w => AppendixC.green (Z ω) a w q v haq
      have hk : Continuous k := by
        exact (GreensCDRP.sheGreen (Z ω) 1).continuous.comp
          (show Continuous (fun z : ℝ => (⟨(d,z,q,v), hdq⟩ :
            GreensCDRP.strictTimeOrderedQuadruples)) from by fun_prop)
      have hl : Continuous (fun p : ℝ × ℝ => l p.2 p.1) := by
        exact (GreensCDRP.sheGreen (Z ω) 1).continuous.comp
          (show Continuous (fun p : ℝ × ℝ => (⟨(a,p.2,d,p.1), had⟩ :
            GreensCDRP.strictTimeOrderedQuadruples)) from by fun_prop)
      have hf : Continuous f := Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
      have hi : ∀ z, Integrable (fun w => l w z * f w) ∧
          (∫ w, l w z * f w) = F z := by
        intro z
        have h := hleft had z
        exact ⟨h.1, h.2.symm⟩
      have ho : Integrable (fun z => k z * F z) := (hright hdq v).1
      have hc : ∀ w, Integrable (fun z => k z * l w z) ∧
          (∫ z, k z * l w z) = K w := by
        intro w
        exact ⟨(hck a w d q v had hdq).1, (hck a w d q v had hdq).2.symm⟩
      obtain ⟨hi', he⟩ := recovery_compose_integrals k f F K l hk hf hl
        (fun z => hp d q z v hdq) (fun w => (Real.exp_pos _).le)
        (fun w z => hp a d w z had) hi ho hc
      exact ⟨hi', (hright hdq v).2.trans he.symm⟩
  have h := hR r t hrt hrt y
  exact ⟨h.1, h.2 ▸ Real.exp_pos _, h.2⟩

end KPZErgodicity
end
