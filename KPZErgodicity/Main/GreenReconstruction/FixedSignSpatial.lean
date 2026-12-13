module

public import KPZErgodicity.Main.GreenReconstruction.SignedSpatialMonotonicity
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannShearJointLaw
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.Monotone

/-! Fixed-slope spatial sign equality, following run `KM-PROVE-FIXED-SIGN-EQUALITY`.
Only accepted reconstruction, spatial order, and shear-law interfaces are used. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

-- The countable spatial event determines the event on all real endpoints.
private theorem spatial_eq_iff_rat (b : SignedCocycle) (lam : ℝ) :
    (∀ t x y : ℝ, b lam .minus ((t,x),(t,y)) = b lam .plus ((t,x),(t,y))) ↔
      ∀ t x y : ℚ, b lam .minus (((t : ℝ),(x : ℝ)),((t : ℝ),(y : ℝ))) =
        b lam .plus (((t : ℝ),(x : ℝ)),((t : ℝ),(y : ℝ))) := by
  refine ⟨fun h t x y => h t x y, ?_⟩
  intro h t x y
  obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto t
  obtain ⟨v, _, _, hv⟩ := Real.exists_seq_rat_strictMono_tendsto x
  obtain ⟨w, _, _, hw⟩ := Real.exists_seq_rat_strictMono_tendsto y
  have hq := (hu.prodMk_nhds hv).prodMk_nhds (hu.prodMk_nhds hw)
  have hm := ((b lam .minus).continuous.tendsto _).comp hq
  have hp := ((b lam .plus).continuous.tendsto _).comp hq
  exact tendsto_nhds_unique (hm.congr' (Eventually.of_forall fun n => h (u n) (v n) (w n))) hp

-- Each fixed-slope evaluation is measurable in the specified cocycle sigma algebra.
private theorem measurable_signed_eval (lam : ℝ) (sig : BusemannSign)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    @Measurable _ _ signedCocycleSigma _ (fun b : SignedCocycle => b lam sig q) := by
  have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun b : SignedCocycle => b lam sig) :=
    Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le sig le_rfl))
  exact (ContinuousMap.measurable_eval q).comp hev

private theorem measurableSet_spatial_eq (lam : ℝ) :
    @MeasurableSet _ signedCocycleSigma
      {b : SignedCocycle | ∀ t x y : ℝ,
        b lam .minus ((t,x),(t,y)) = b lam .plus ((t,x),(t,y))} := by
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  simp only [spatial_eq_iff_rat, Set.ofPred_forall]
  exact MeasurableSet.iInter fun t : ℚ => MeasurableSet.iInter fun x : ℚ =>
    MeasurableSet.iInter fun y : ℚ =>
      measurableSet_eq_fun (measurable_signed_eval lam .minus _) (measurable_signed_eval lam .plus _)

-- Shear translates every same-time pair by the same real amount.
private theorem spatial_eq_shear_iff (b : SignedCocycle) (lam r c : ℝ) :
    (∀ t x y : ℝ, signedCocycleShear r c b lam .minus ((t,x),(t,y)) =
      signedCocycleShear r c b lam .plus ((t,x),(t,y))) ↔
    (∀ t x y : ℝ, b (lam+c) .minus ((t,x),(t,y)) =
      b (lam+c) .plus ((t,x),(t,y))) := by
  constructor
  · intro h t x y
    have heq := h t (x+c*(t-r)) (y+c*(t-r))
    change b (lam+c) .minus ((t,x+c*(t-r)-c*(t-r)),(t,y+c*(t-r)-c*(t-r))) - _ =
      b (lam+c) .plus ((t,x+c*(t-r)-c*(t-r)),(t,y+c*(t-r)-c*(t-r))) - _ at heq
    simp only [add_sub_cancel_right] at heq
    exact sub_left_injective heq
  · intro h t x y
    change b (lam+c) .minus ((t,x-c*(t-r)),(t,y-c*(t-r))) - _ =
      b (lam+c) .plus ((t,x-c*(t-r)),(t,y-c*(t-r))) - _
    rw [h]

private theorem arctan_norm_le (a : ℝ) : ‖Real.arctan a‖ ≤ Real.pi / 2 := by
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan a).le, (Real.arctan_lt_pi_div_two a).le⟩

-- A common deterministic continuity point works for every rational forward edge.
private theorem exists_spatial_eq_slope
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B) :
    ∃ lam : ℝ, ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      ∀ t x y : ℝ, B ω lam .minus ((t,x),(t,y)) = B ω lam .plus ((t,x),(t,y)) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  let μ := HermiteSobolev.completedMeasure P
  let : IsProbabilityMeasure μ := ⟨measure_univ (μ := P)⟩
  let E := {e : ℚ × ℚ × ℚ // e.2.1 < e.2.2}
  let edge (e : E) : (ℝ × ℝ) × (ℝ × ℝ) :=
    (((e.1.1 : ℝ),(e.1.2.1 : ℝ)),((e.1.1 : ℝ),(e.1.2.2 : ℝ)))
  have hord := original_noise_busemann_spatial_slope_monotonicity P W hW Z hZ B hB
  -- Bounded measurable transforms are integrable for every fixed slope and sign.
  have hInt (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
      Integrable (fun ω => Real.arctan (B ω lam sig q)) μ := by
    have hm := Real.continuous_arctan.measurable.comp ((measurable_signed_eval lam sig q).comp hB.1)
    exact (integrable_const (Real.pi / 2)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω => arctan_norm_le (B ω lam sig q))
  let F (e : E) (lam : ℝ) := ∫ ω, Real.arctan (B ω lam .minus (edge e)) ∂μ
  have hMono (e : E) : Monotone (F e) := by
    intro a b hab
    rcases hab.eq_or_lt with heq | hlt
    · rw [heq]
    · apply integral_mono_ae (hInt a .minus (edge e)) (hInt b .minus (edge e))
      filter_upwards [hord] with ω hω
      have ho := hω (e.1.1 : ℝ) (e.1.2.1 : ℝ) (e.1.2.2 : ℝ) a b
        (by exact_mod_cast e.property) hlt
      exact Real.arctan_mono (ho.1.trans ho.2.1)
  -- Remove the countable union of the monotone functions' discontinuities.
  let D : Set ℝ := ⋃ e : E, {a | ¬ ContinuousAt (F e) a}
  have hD : D.Countable := Set.countable_iUnion fun e => (hMono e).countable_not_continuousAt
  obtain ⟨lam, hlam⟩ : ∃ lam, lam ∉ D := (Set.ne_univ_iff_exists_notMem D).mp (by
    intro heq
    exact Set.not_countable_univ (heq ▸ hD))
  have hcont (e : E) : ContinuousAt (F e) lam := by
    by_contra hn
    exact hlam (Set.mem_iUnion.mpr ⟨e, hn⟩)
  have heq (e : E) : ∀ᵐ ω ∂μ,
      B ω lam .minus (edge e) = B ω lam .plus (edge e) := by
    obtain ⟨u, _, hu, htu⟩ := Real.exists_seq_rat_strictMono_tendsto lam
    obtain ⟨v, _, hv, htv⟩ := Real.exists_seq_rat_strictAnti_tendsto lam
    let lift (a : ℕ → ℚ) : ℕ → DenseSlopeIndex rationalBusemannSlopes :=
      fun n => ⟨(a n : ℝ), ⟨a n, rfl⟩⟩
    have huD : Tendsto (lift u) atTop
        (comap (fun a : DenseSlopeIndex rationalBusemannSlopes => (a : ℝ)) (𝓝[<] lam)) :=
      tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨htu, Eventually.of_forall hu⟩)
    have hvD : Tendsto (lift v) atTop
        (comap (fun a : DenseSlopeIndex rationalBusemannSlopes => (a : ℝ)) (𝓝[>] lam)) :=
      tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨htv, Eventually.of_forall hv⟩)
    -- Dense signed limits and bounded convergence identify both expectation limits.
    have hlow : Tendsto (fun n => F e (u n)) atTop
        (𝓝 (∫ ω, Real.arctan (B ω lam .minus (edge e)) ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => Real.pi / 2)
      · intro n
        exact (hInt (u n) .minus (edge e)).aestronglyMeasurable
      · exact integrable_const _
      · intro n
        exact Eventually.of_forall fun ω => arctan_norm_le (B ω (u n) .minus (edge e))
      · filter_upwards [hB.2.2.2] with ω hω
        exact Real.continuous_arctan.continuousAt.tendsto.comp ((hω.2 lam .minus (edge e)).comp huD)
    have hhigh : Tendsto (fun n => F e (v n)) atTop
        (𝓝 (∫ ω, Real.arctan (B ω lam .plus (edge e)) ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => Real.pi / 2)
      · intro n
        exact (hInt (v n) .minus (edge e)).aestronglyMeasurable
      · exact integrable_const _
      · intro n
        exact Eventually.of_forall fun ω => arctan_norm_le (B ω (v n) .minus (edge e))
      · filter_upwards [hB.2.2.2] with ω hω
        exact Real.continuous_arctan.continuousAt.tendsto.comp ((hω.2 lam .plus (edge e)).comp hvD)
    have hleft := tendsto_nhds_unique ((hcont e).tendsto.comp htu) hlow
    have hright := tendsto_nhds_unique ((hcont e).tendsto.comp htv) hhigh
    have hexpect := hleft.symm.trans hright
    -- Ordered integrable variables with equal expectations agree almost surely.
    have hle : (fun ω => Real.arctan (B ω lam .minus (edge e))) ≤ᵐ[μ]
        (fun ω => Real.arctan (B ω lam .plus (edge e))) := by
      filter_upwards [hord] with ω hω
      exact Real.arctan_mono (hω (e.1.1 : ℝ) (e.1.2.1 : ℝ) (e.1.2.2 : ℝ)
        lam (lam+1) (by exact_mod_cast e.property) (by linarith)).1
    have hae := (integral_eq_iff_of_ae_le (hInt lam .minus (edge e))
      (hInt lam .plus (edge e)) hle).mp hexpect
    filter_upwards [hae] with ω hω
    exact Real.arctan_injective hω
  -- Intersect only the countable rational family, then include zero and reverse edges.
  have hall : ∀ᵐ ω ∂μ, ∀ e : E,
      B ω lam .minus (edge e) = B ω lam .plus (edge e) := ae_all_iff.mpr heq
  refine ⟨lam, ?_⟩
  filter_upwards [hall, original_noise_busemann_additivity P W Z B hB] with ω hω ha
  apply (spatial_eq_iff_rat (B ω) lam).mpr
  intro t x y
  have hz (sig : BusemannSign) (a : ℝ) : B ω lam sig (((t : ℝ),a),((t : ℝ),a)) = 0 := by
    have h := ha lam sig t a t a t a
    linarith
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact hω ⟨(t,x,y), hxy⟩
  · subst y
    rw [hz .minus, hz .plus]
  · have hforward := hω ⟨(t,y,x), hyx⟩
    have hm := ha lam .minus t x t y t x
    have hp := ha lam .plus t x t y t x
    rw [hz .minus] at hm
    rw [hz .plus] at hp
    change B ω lam .minus (((t : ℝ),(y : ℝ)),((t : ℝ),(x : ℝ))) =
      B ω lam .plus (((t : ℝ),(y : ℝ)),((t : ℝ),(x : ℝ))) at hforward
    linarith only [hm, hp, hforward]

/-- For each fixed slope, the two signs agree simultaneously on all same-time
spatial edges. This uses `original_noise_busemann_spatial_slope_monotonicity`,
the dense limits of `is_original_noise_busemann`, and
`busemann_shear_joint_law_provider`, following run `KM-PROVE-FIXED-SIGN-EQUALITY`.
The slope is fixed before taking the almost-everywhere event. -/
theorem original_noise_busemann_fixed_slope_spatial_sign_eq
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ t x y : ℝ, B ω lam .minus ((t,x),(t,y)) = B ω lam .plus ((t,x),(t,y)) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨lam₀, h₀⟩ := exists_spatial_eq_slope P.1 W hW Z hZ B hB
  -- At slope lam₀, shear reads the original slope lam₀ + (lam - lam₀).
  have hid := busemann_shear_joint_law_provider ι P W hW hrecall Z hZ B hB 0 (lam-lam₀)
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  have hshift := hid.symm.ae_snd (measurableSet_spatial_eq lam₀) h₀
  filter_upwards [hshift] with ω hω
  -- The measurable event already includes every real translated endpoint.
  have h := (spatial_eq_shear_iff (B ω) lam₀ 0 (lam-lam₀)).mp hω
  have hs : lam₀ + (lam-lam₀) = lam := by ring
  rw [hs] at h
  exact h

end KPZErgodicity
end
