module

public import KPZErgodicity.Main.Busemann.GreenBridgeComparison
public import KPZErgodicity.Main.Busemann.GreenRatioInterior

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity

/-- The Green profile weighted by a later Green kernel is integrable. This is the
Chapman–Kolmogorov step in `runs/KM-PROVE-BUSEMANN-SHIFT-ASSEMBLY/source-time-plan.md`
step 3, using the identity and integrability from `green_chapman_kolmogorov_ae` (`green-band-mixture-integral-comparison`). -/
theorem green_bridge_profile_integrable
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g d u t y hdt *
        AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt *
          AppendixC.green g r v d u hrd)
    (d z s x t y : ℝ) (hds : d < s) (hst : s < t) :
    0 < AppendixC.green g d z s x hds ∧
    Integrable (fun u : ℝ => AppendixC.green g s u t y hst *
      (AppendixC.green g d z s u hds / AppendixC.green g d z s x hds)) ∧
    (∫ u : ℝ, AppendixC.green g s u t y hst *
      (AppendixC.green g d z s u hds / AppendixC.green g d z s x hds)) =
      AppendixC.green g d z t y (hds.trans hst) / AppendixC.green g d z s x hds := by
  -- Rank one gives a positive normalizer.
  have hp := hg 1 (by decide) d s hds 1 (fun _ => x) (fun _ => z)
    (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
    (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
  change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
    AppendixC.green g d z s x hds)) at hp
  rw [Matrix.det_fin_one] at hp
  -- Chapman–Kolmogorov gives the integral and its exact mass.
  have hi := (hck d z s t y hds hst).1
  refine ⟨hp, ?_, ?_⟩
  · simpa only [div_eq_mul_inv, mul_assoc] using
      hi.mul_const (AppendixC.green g d z s x hds)⁻¹
  · simp only [div_eq_mul_inv, ← mul_assoc, integral_mul_const, ← (hck d z s t y hds hst).2]


/-- The band mixture and its error against the lower profile are integrable against
any later Green kernel. This is the integrability step of
`runs/KM-PROVE-BUSEMANN-SHIFT-ASSEMBLY/source-time-plan.md` step 3, using
`green_band_mixture_comparison` and `green_bridge_profile_integrable`
(`green-band-mixture-integral-comparison`). -/
theorem green_band_mixture_weighted_integrable
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g d u t y hdt *
        AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt *
          AppendixC.green g r v d u hrd)
    (a d s v lo hi x t y : ℝ) (had : a < d) (hds : d < s)
    (hband : lo < hi) (hst : s < t) :
    let B := fun u => ∫ z in Set.Ioo lo hi, AppendixC.green g a v d z had *
      AppendixC.green g d z s u hds
    let M := fun u => B u / B x
    let L := fun u => AppendixC.green g d lo s u hds / AppendixC.green g d lo s x hds
    let K := fun u => AppendixC.green g s u t y hst
    Integrable (fun u => K u * M u) ∧ Integrable (fun u => K u * L u) ∧
      Integrable (fun u => K u * |M u - L u|) := by
  dsimp only
  let B := fun u => ∫ z in Set.Ioo lo hi, AppendixC.green g a v d z had *
    AppendixC.green g d z s u hds
  let M := fun u => B u / B x
  let L := fun u => AppendixC.green g d lo s u hds / AppendixC.green g d lo s x hds
  let H := fun u => AppendixC.green g d hi s u hds / AppendixC.green g d hi s x hds
  let K := fun u => AppendixC.green g s u t y hst
  change Integrable (fun u => K u * M u) ∧ Integrable (fun u => K u * L u) ∧
    Integrable (fun u => K u * |M u - L u|)
  -- CK gives both outer weighted profiles and positive denominators.
  have hlo := green_bridge_profile_integrable g hg hck d lo s x t y hds hst
  have hhi := green_bridge_profile_integrable g hg hck d hi s x t y hds hst
  have hkl : Integrable (fun u => K u * L u) := hlo.2.1
  have hkh : Integrable (fun u => K u * H u) := hhi.2.1
  have hpos (r q : ℝ) (hrq : r < q) (v w : ℝ) :
      0 < AppendixC.green g r v q w hrq := by
    have h := hg 1 (by decide) r q hrq 1 (fun _ => w) (fun _ => v)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
    change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
      AppendixC.green g r v q w hrq)) at h
    rw [Matrix.det_fin_one] at h
    exact h
  have hK (u : ℝ) : 0 ≤ K u := (hpos s t hst u y).le
  have hL (u : ℝ) : 0 ≤ L u := (div_pos (hpos d s hds lo u) hlo.1).le
  have hH (u : ℝ) : 0 ≤ H u := (div_pos (hpos d s hds hi u) hhi.1).le
  -- Joint continuity makes the band integral measurable in its endpoint.
  have hgreen : Continuous (fun p : ℝ × ℝ => AppendixC.green g d p.2 s p.1 hds) := by
    have hf : Continuous (fun p : ℝ × ℝ => g (⟨(d, p.2, s, p.1), hds.le⟩, (1 : ℝ))) := by
      apply g.continuous.comp
      fun_prop
    have hh : Continuous (fun p : ℝ × ℝ => GreensCDRP.heat (s - d) (p.1 - p.2)) := by
      unfold GreensCDRP.heat
      fun_prop
    exact hh.mul hf
  have hw : Continuous (fun z => AppendixC.green g a v d z had) := by
    have hf : Continuous (fun z : ℝ => g (⟨(a, v, d, z), had.le⟩, (1 : ℝ))) := by
      apply g.continuous.comp
      fun_prop
    have hh : Continuous (fun z : ℝ => GreensCDRP.heat (d - a) (z - v)) := by
      unfold GreensCDRP.heat
      fun_prop
    exact hh.mul hf
  have hmB : Measurable B := by
    have hh : Measurable (fun p : ℝ × ℝ => AppendixC.green g a v d p.2 had *
        AppendixC.green g d p.2 s p.1 hds) :=
      (hw.measurable.comp measurable_snd).mul hgreen.measurable
    exact hh.stronglyMeasurable.integral_prod_right' |>.measurable
  have hmL : Measurable L := by
    exact (hgreen.measurable.comp (measurable_id.prodMk measurable_const)).div_const _
  have hmK : Measurable K := by
    have hf : Continuous (fun u : ℝ => g (⟨(s, u, t, y), hst.le⟩, (1 : ℝ))) := by
      apply g.continuous.comp
      fun_prop
    have hh : Continuous (fun u : ℝ => GreensCDRP.heat (t - s) (y - u)) := by
      unfold GreensCDRP.heat
      fun_prop
    exact (hh.mul hf).measurable
  have hmM : Measurable M := hmB.div_const _
  have hc := green_band_mixture_comparison g hg a d s v lo hi x had hds hband
  have hM (u : ℝ) : 0 ≤ M u := (hc.2.2.1 u).le
  have hbound (u : ℝ) : M u ≤ L u + H u := by
    rcases le_total x u with hu | hu
    · have h := (hc.2.2.2.1 u hu).2
      dsimp only at h
      linarith [hL u]
    · have h := (hc.2.2.2.2.1 u hu).2
      dsimp only at h
      linarith [hH u]
  have hmajor : Integrable (fun u => K u * (L u + H u)) := by
    convert hkl.add hkh using 1
    ext u
    simp only [Pi.add_apply, mul_add]
  -- The bracket bounds the mixture and its error by the outer profiles.
  have hmi : Integrable (fun u => K u * M u) := by
    apply hmajor.mono_nonneg (hmK.mul hmM).aestronglyMeasurable
      (Eventually.of_forall fun u => mul_nonneg (hK u) (hM u))
    exact Eventually.of_forall fun u => mul_le_mul_of_nonneg_left (hbound u) (hK u)
  have hei : Integrable (fun u => K u * |M u - L u|) := by
    apply hmajor.mono_nonneg (hmK.mul (continuous_abs.measurable.comp (hmM.sub hmL))).aestronglyMeasurable
      (Eventually.of_forall fun u => mul_nonneg (hK u) (abs_nonneg _))
    apply Eventually.of_forall
    intro u
    apply mul_le_mul_of_nonneg_left _ (hK u)
    have hb := hc.2.2.2.2.2.2 u
    dsimp only at hb
    exact hb.trans ((abs_sub _ _).trans (by rw [abs_of_nonneg (hH u), abs_of_nonneg (hL u), add_comm]))
  exact ⟨hmi, hkl, hei⟩


/-- On a measurable exterior, a small kernel quotient bounds the weighted band
error by the two later-kernel masses. This is the exterior step of
`runs/KM-PROVE-BUSEMANN-SHIFT-ASSEMBLY/source-time-plan.md` step 3, using the
bracket of `green_band_mixture_comparison` (`green-band-mixture-integral-comparison`). -/
theorem green_band_exterior_integral_estimate
    (O : Set ℝ) (hO : MeasurableSet O) (ε : ℝ) (hε : 0 ≤ ε)
    (K J L M H : ℝ → ℝ)
    (hK : ∀ u, 0 ≤ K u) (hJ : ∀ u, 0 ≤ J u)
    (hL : ∀ u, 0 ≤ L u) (hH : ∀ u, 0 ≤ H u)
    (hquot : ∀ u ∈ O, K u ≤ ε * J u)
    (hbracket : ∀ u, |M u - L u| ≤ |H u - L u|)
    (herr : Integrable (fun u => K u * |M u - L u|))
    (hJL : Integrable (fun u => J u * L u))
    (hJH : Integrable (fun u => J u * H u)) :
    (∫ u in O, K u * |M u - L u|) ≤
      ε * ((∫ u, J u * L u) + ∫ u, J u * H u) := by
  -- Positivity and the bracket give the profile bound.
  have hpoint (u : ℝ) (hu : u ∈ O) : K u * |M u - L u| ≤
      ε * (J u * L u + J u * H u) := by
    have hb : |M u - L u| ≤ L u + H u := by
      calc
        |M u - L u| ≤ |H u - L u| := hbracket u
        _ ≤ |H u| + |L u| := abs_sub _ _
        _ = L u + H u := by rw [abs_of_nonneg (hH u), abs_of_nonneg (hL u), add_comm]
    have hp : 0 ≤ L u + H u := add_nonneg (hL u) (hH u)
    calc
      K u * |M u - L u| ≤ K u * (L u + H u) :=
        mul_le_mul_of_nonneg_left hb (hK u)
      _ ≤ (ε * J u) * (L u + H u) := mul_le_mul_of_nonneg_right (hquot u hu) hp
      _ = ε * (J u * L u + J u * H u) := by ring
  have hsum : Integrable (fun u => J u * L u + J u * H u) := by
    convert hJL.add hJH using 1
  have hnonneg : ∀ᵐ u, 0 ≤ J u * L u + J u * H u :=
    Eventually.of_forall fun u => add_nonneg (mul_nonneg (hJ u) (hL u))
      (mul_nonneg (hJ u) (hH u))
  calc
    (∫ u in O, K u * |M u - L u|) ≤
        ∫ u in O, ε * (J u * L u + J u * H u) :=
      integral_mono_ae herr.restrict (hsum.restrict.const_mul ε)
        (ae_restrict_of_forall_mem hO hpoint)
    _ = ε * (∫ u in O, J u * L u + J u * H u) := integral_const_mul _ _
    _ ≤ ε * ∫ u, J u * L u + J u * H u :=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral hsum hnonneg) hε
    _ = ε * ((∫ u, J u * L u) + ∫ u, J u * H u) := by
      rw [integral_add hJL hJH]


/-- The compact band error is controlled by the endpoint relative error and the
later-kernel mass. This is the compact step of
`runs/KM-PROVE-BUSEMANN-SHIFT-ASSEMBLY/source-time-plan.md` step 3, using
`green_ratio_interior_estimate` (`green-band-mixture-integral-comparison`). -/
theorem green_band_compact_integral_estimate
    (a b δ D : ℝ) (hab : a ≤ b) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (K J L M H : ℝ → ℝ)
    (hKJ : ∀ u ∈ Set.Icc a b, K u ≤ D * J u)
    (hJ : ∀ u, 0 ≤ J u) (hL : ∀ u, 0 < L u)
    (hmono : MonotoneOn (fun u => H u / L u) (Set.Icc a b))
    (ha : |H a / L a - 1| ≤ δ) (hb : |H b / L b - 1| ≤ δ)
    (hbracket : ∀ u, |M u - L u| ≤ |H u - L u|)
    (herrK : Integrable (fun u => K u * |M u - L u|))
    (herrJ : Integrable (fun u => J u * |M u - L u|))
    (hbase : Integrable (fun u => J u * L u)) :
    (∫ u in Set.Icc a b, K u * |M u - L u|) ≤
      D * (δ * ∫ u, J u * L u) := by
  -- Compare the kernels on the compact interval.
  have hpoint : ∀ᵐ u ∂(volume.restrict (Set.Icc a b)),
      K u * |M u - L u| ≤ D * (J u * |M u - L u|) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    calc
      K u * |M u - L u| ≤ (D * J u) * |M u - L u| :=
        mul_le_mul_of_nonneg_right (hKJ u hu) (abs_nonneg _)
      _ = D * (J u * |M u - L u|) := by ring
  have hcompare := integral_mono_ae herrK.restrict (herrJ.restrict.const_mul D) hpoint
  rw [integral_const_mul] at hcompare
  -- Endpoint monotonicity bounds the integral against J.
  have hi := green_ratio_interior_estimate volume a b δ hab hδ J L M H (fun u _ => hL u) hmono ha hb
    (Eventually.of_forall hbracket) (Eventually.of_forall hJ)
    (Eventually.of_forall fun u => mul_nonneg (hJ u) (hL u).le) herrJ hbase
  exact hcompare.trans (mul_le_mul_of_nonneg_left hi hD)

/-- On a compact interval, one later Green kernel is bounded by a constant
multiple of another. This is the compact kernel comparison in
`runs/KM-PROVE-BUSEMANN-SHIFT-ASSEMBLY/source-time-plan.md` step 3, using
`GreensCDRP.NormalizedGreenFunction` and
`GreensCDRP.HasStrictlyTotallyPositiveGreenFunction`
(`green-band-mixture-integral-comparison`). -/
theorem green_bridge_compact_kernel_bound
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t e y a b : ℝ) (hst : s < t) (hse : s < e) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u ∈ Set.Icc a b,
      AppendixC.green g s u t y hst ≤ D * AppendixC.green g s u e 0 hse := by
  -- Continuity and strict positivity make the quotient continuous.
  have hc (q w : ℝ) (hsq : s < q) :
      Continuous (fun u => AppendixC.green g s u q w hsq) := by
    have hf : Continuous (fun u : ℝ => g (⟨(s, u, q, w), hsq.le⟩, (1 : ℝ))) := by
      apply g.continuous.comp
      fun_prop
    have hh : Continuous (fun u : ℝ => GreensCDRP.heat (q - s) (w - u)) := by
      unfold GreensCDRP.heat
      fun_prop
    exact hh.mul hf
  have hp (u : ℝ) : 0 < AppendixC.green g s u e 0 hse := by
    have h := hg 1 (by decide) s e hse 1 (fun _ => (0 : ℝ)) (fun _ => u)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
    change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
      AppendixC.green g s u e 0 hse)) at h
    rwa [Matrix.det_fin_one] at h
  have hcont : Continuous (fun u => AppendixC.green g s u t y hst /
      AppendixC.green g s u e 0 hse) :=
    (hc t y hst).div (hc e 0 hse) (fun u => ne_of_gt (hp u))
  -- Compactness bounds the quotient uniformly on the interval.
  obtain ⟨D, hD⟩ := isCompact_Icc.bddAbove_image hcont.continuousOn
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro u hu
  have hq : AppendixC.green g s u t y hst / AppendixC.green g s u e 0 hse ≤
      max D 0 := (hD ⟨u, hu, rfl⟩).trans (le_max_left _ _)
  exact (div_le_iff₀ (hp u)).1 hq


/-- The actual Green band mixture has vanishing weighted absolute error against
its lower endpoint profile, and hence vanishing difference of weighted integrals.
This is `runs/KM-PROVE-BUSEMANN-SHIFT-ASSEMBLY/source-time-plan.md` step 3,
using `green_band_mixture_comparison`, `green_band_product_integrable_pos`, and
`green_ratio_interior_estimate` (`green-band-mixture-integral-comparison`). -/
theorem green_band_mixture_integral_comparison
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g d u t y hdt *
        AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt *
          AppendixC.green g r v d u hrd)
    (s x t y e : ℝ) (hst : s < t) (hte : t < e) (_hes : e < s + 1)
    (a d v lo hi : ℕ → ℝ) (had : ∀ j, a j < d j)
    (hds : ∀ j, d j < s) (hband : ∀ j, lo j < hi j) :
    let P := fun j z u => AppendixC.green g (d j) z s u (hds j) /
      AppendixC.green g (d j) z s x (hds j)
    let B := fun j u => ∫ z in Set.Ioo (lo j) (hi j),
      AppendixC.green g (a j) (v j) (d j) z (had j) *
        AppendixC.green g (d j) z s u (hds j)
    let M := fun j u => B j u / B j x
    let L := fun j u => P j (lo j) u
    let H := fun j u => P j (hi j) u
    let K := fun u => AppendixC.green g s u t y hst
    let J := fun u => AppendixC.green g s u e 0 (hst.trans hte)
    (∀ R : ℕ, 1 ≤ R →
      Tendsto (fun j => H j (-(R : ℝ)) / L j (-(R : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun j => H j (R : ℝ) / L j (R : ℝ)) atTop (𝓝 1)) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop,
      (∫ u, J u * L j u) ≤ C ∧ (∫ u, J u * H j u) ≤ C) →
    (∀ ε : ℝ, 0 < ε → ∃ R : ℕ, 1 ≤ R ∧
      ∀ u ∉ Set.Icc (-(R : ℝ)) (R : ℝ), K u / J u ≤ ε) →
    (∀ j, Integrable (fun u => K u * M j u) ∧
      Integrable (fun u => K u * L j u) ∧
      Integrable (fun u => K u * |M j u - L j u|)) ∧
    Tendsto (fun j => ∫ u, K u * |M j u - L j u|) atTop (𝓝 0) ∧
    Tendsto (fun j => (∫ u, K u * M j u) - ∫ u, K u * L j u) atTop (𝓝 0) := by
  intro P B M L H K J hend hmass htail
  -- CK and the band bracket give integrability, including every initial index.
  have hint (j : ℕ) := green_band_mixture_weighted_integrable g hg hck
    (a j) (d j) s (v j) (lo j) (hi j) x t y (had j) (hds j) (hband j) hst
  have hintJ (j : ℕ) := green_band_mixture_weighted_integrable g hg hck
    (a j) (d j) s (v j) (lo j) (hi j) x e 0 (had j) (hds j) (hband j) (hst.trans hte)
  have hJH (j : ℕ) : Integrable (fun u => J u * H j u) :=
    (green_bridge_profile_integrable g hg hck (d j) (hi j) s x e 0
      (hds j) (hst.trans hte)).2.1
  have hp (r q : ℝ) (hrq : r < q) (z w : ℝ) :
      0 < AppendixC.green g r z q w hrq :=
    (green_bridge_profile_integrable g hg hck r z q w (q + 1) 0 hrq (by linarith)).1
  have hK (u : ℝ) : 0 ≤ K u := (hp s t hst u y).le
  have hJ (u : ℝ) : 0 < J u := hp s e (hst.trans hte) u 0
  have hL (j : ℕ) (u : ℝ) : 0 < L j u :=
    div_pos (hp (d j) s (hds j) (lo j) u) (hp (d j) s (hds j) (lo j) x)
  have hH (j : ℕ) (u : ℝ) : 0 ≤ H j u :=
    (div_pos (hp (d j) s (hds j) (hi j) u) (hp (d j) s (hds j) (hi j) x)).le
  have hcomp (j : ℕ) := green_band_mixture_comparison g hg
    (a j) (d j) s (v j) (lo j) (hi j) x (had j) (hds j) (hband j)
  have hbr (j : ℕ) (u : ℝ) : |M j u - L j u| ≤ |H j u - L j u| :=
    (hcomp j).2.2.2.2.2.2 u
  obtain ⟨C, hC, hmass⟩ := hmass
  have hlim : Tendsto (fun j => ∫ u, K u * |M j u - L j u|) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro b hb
      exact Eventually.of_forall fun j => hb.trans_le
        (integral_nonneg fun u => mul_nonneg (hK u) (abs_nonneg _))
    · intro ε hε
      -- Choose the exterior tolerance first, then fix its compact interval.
      let η := ε / (4 * (C + 1))
      have hη : 0 < η := div_pos hε (by positivity)
      obtain ⟨R, hR, htailR⟩ := htail η hη
      obtain ⟨D, hD, hKD⟩ := green_bridge_compact_kernel_bound g hg s t e y
        (-(R : ℝ)) (R : ℝ) hst (hst.trans hte)
      let δ := ε / (4 * (D + 1) * (C + 1))
      have hδ : 0 < δ := div_pos hε (by positivity)
      have hends := hend R hR
      have ha : ∀ᶠ j in atTop, |H j (-(R : ℝ)) / L j (-(R : ℝ)) - 1| ≤ δ := by
        have hh := (tendsto_order.1 ((hends.1.sub_const 1).abs)).2 δ (by simpa only [sub_self, abs_zero] using hδ)
        simpa only [sub_self, abs_zero] using hh.mono (fun j hj => hj.le)
      have hb : ∀ᶠ j in atTop, |H j (R : ℝ) / L j (R : ℝ) - 1| ≤ δ := by
        have hh := (tendsto_order.1 ((hends.2.sub_const 1).abs)).2 δ (by simpa only [sub_self, abs_zero] using hδ)
        simpa only [sub_self, abs_zero] using hh.mono (fun j hj => hj.le)
      filter_upwards [hmass, ha, hb] with j hj hja hjb
      -- On the compact, endpoint convergence controls the relative error.
      have hc := green_band_compact_integral_estimate (-(R : ℝ)) (R : ℝ) δ D
        (by have h : (0 : ℝ) ≤ R := Nat.cast_nonneg R; linarith) hδ.le hD K J (L j) (M j) (H j) hKD (fun u => (hJ u).le)
        (hL j) ((hcomp j).2.2.2.2.2.1.monotoneOn _) hja hjb (hbr j)
        (hint j).2.2 (hintJ j).2.2 (hintJ j).2.1
      have hc' : (∫ u in Set.Icc (-(R : ℝ)) (R : ℝ), K u * |M j u - L j u|) ≤
          D * (δ * C) := hc.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hj.1 hδ.le) hD)
      -- On the exterior, the small quotient controls both endpoint masses.
      have he := green_band_exterior_integral_estimate
        (Set.Icc (-(R : ℝ)) (R : ℝ))ᶜ measurableSet_Icc.compl η hη.le
        K J (L j) (M j) (H j) hK (fun u => (hJ u).le)
        (fun u => (hL j u).le) (hH j)
        (fun u hu => (div_le_iff₀ (hJ u)).1 (htailR u hu))
        (hbr j) (hint j).2.2 (hintJ j).2.1 (hJH j)
      have he' : (∫ u in (Set.Icc (-(R : ℝ)) (R : ℝ))ᶜ,
          K u * |M j u - L j u|) ≤ η * (C + C) :=
        he.trans (mul_le_mul_of_nonneg_left (add_le_add hj.1 hj.2) hη.le)
      have hηeq : η * (4 * (C + 1)) = ε := div_mul_cancel₀ _ (by positivity)
      have hδeq : δ * (4 * (D + 1) * (C + 1)) = ε :=
        div_mul_cancel₀ _ (by positivity)
      have hsmall : D * (δ * C) + η * (C + C) < ε := by
        nlinarith only [hηeq, hδeq, hη, hδ, hD, hC,
          mul_nonneg hD hδ.le, mul_nonneg hC hδ.le]
      rw [← integral_add_compl measurableSet_Icc (hint j).2.2]
      exact (add_le_add hc' he').trans_lt hsmall
  refine ⟨hint, hlim, ?_⟩
  -- The absolute error integral dominates the difference of the two integrals.
  have hb (j : ℕ) : |(∫ u, K u * M j u) - ∫ u, K u * L j u| ≤
      ∫ u, K u * |M j u - L j u| := by
    rw [← integral_sub (hint j).1 (hint j).2.1]
    calc
      |∫ u, K u * M j u - K u * L j u| ≤
          ∫ u, |K u * M j u - K u * L j u| := abs_integral_le_integral_abs
      _ = ∫ u, K u * |M j u - L j u| := by
        apply integral_congr_ae
        exact Eventually.of_forall fun u => by
          dsimp only
          rw [← mul_sub, abs_mul, abs_of_nonneg (hK u)]
  apply tendsto_order.2
  constructor
  · intro b hb0
    filter_upwards [(tendsto_order.1 hlim).2 (-b) (by linarith)] with j hj
    have hh := (abs_le.1 (hb j)).1
    linarith
  · intro b hb0
    filter_upwards [(tendsto_order.1 hlim).2 b hb0] with j hj
    exact lt_of_le_of_lt (le_trans (le_abs_self _) (hb j)) hj

end KPZErgodicity
