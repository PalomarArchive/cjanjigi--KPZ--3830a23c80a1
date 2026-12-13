module

public import KPZErgodicity.Main.Busemann.GreenBridgeComparison
public import KPZErgodicity.Main.Busemann.GreenRealLimit
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory

namespace KPZErgodicity

/-- The retained band and its exterior partition the Chapman–Kolmogorov mass,
and the retained fraction is positive. This uses
`green_band_product_integrable_pos` and the deterministic conclusion of
`green_chapman_kolmogorov_ae` (green-band-mixture-retained-identity;
`runs/KM-PROVE-BRIDGE-INTEGRAL/prompt-prover.md`,
`runs/KM-PROVE-BRIDGE-EXTERIOR/prompt-prover.md`). -/
theorem green_band_retained_fraction
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g d u t y hdt *
        AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt * AppendixC.green g r v d u hrd)
    (a d s v lo hi x : ℝ) (had : a < d) (hds : d < s) (hband : lo < hi) :
    let I := Set.Ioo lo hi
    let B := ∫ z in I, AppendixC.green g a v d z had * AppendixC.green g d z s x hds
    let D := AppendixC.green g a v s x (had.trans hds)
    let O := ∫ z in Iᶜ, AppendixC.green g d z s x hds * AppendixC.green g a v d z had
    IntegrableOn (fun z => AppendixC.green g a v d z had *
      AppendixC.green g d z s x hds) I ∧
    IntegrableOn (fun z => AppendixC.green g d z s x hds *
      AppendixC.green g a v d z had) Iᶜ ∧
    0 < B ∧ 0 < D ∧ 0 < 1 - O / D ∧ 1 - O / D = B / D := by
  dsimp only
  -- CK gives the full mass and integrability; positivity gives the band mass.
  have hc := hck a v d s x had hds
  have hb := green_band_product_integrable_pos g hg a d s v lo hi x had hds hband
  have hs := integral_add_compl (s := Set.Ioo lo hi) measurableSet_Ioo hc.1
  have hband_eq : (∫ z in Set.Ioo lo hi, AppendixC.green g d z s x hds *
      AppendixC.green g a v d z had) =
      ∫ z in Set.Ioo lo hi, AppendixC.green g a v d z had *
        AppendixC.green g d z s x hds := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun _ => mul_comm _ _)
  rw [hband_eq, ← hc.2] at hs
  -- The band and exterior partition the full integral.
  have hD : 0 < AppendixC.green g a v s x (had.trans hds) := by
    have h := hg 1 (by decide) a s (had.trans hds) 1 (fun _ => x) (fun _ => v)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
    change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
      AppendixC.green g a v s x (had.trans hds))) at h
    rwa [Matrix.det_fin_one] at h
  -- Divide the partition identity by the positive full mass.
  have he : 1 - (∫ z in (Set.Ioo lo hi)ᶜ, AppendixC.green g d z s x hds *
      AppendixC.green g a v d z had) / AppendixC.green g a v s x (had.trans hds) =
      (∫ z in Set.Ioo lo hi, AppendixC.green g a v d z had *
        AppendixC.green g d z s x hds) / AppendixC.green g a v s x (had.trans hds) := by
    apply (eq_div_iff (ne_of_gt hD)).2
    field_simp
    linarith only [hs]
  exact ⟨hb.1, hc.1.restrict, hb.2, hD, he ▸ div_pos hb.2 hD, he⟩


-- The rank-one minor is the positivity used throughout the bridge integral.
private theorem bridge_green_pos (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (r q : ℝ) (hrq : r < q) (z w : ℝ) :
    0 < AppendixC.green g r z q w hrq := by
  have h := hg 1 (by decide) r q hrq 1 (fun _ => w) (fun _ => z)
    (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
    (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
  change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
    AppendixC.green g r z q w hrq)) at h
  rwa [Matrix.det_fin_one] at h

/-- CK and positivity justify Fubini for the restricted Green product and identify
its integral. Uses `green_band_product_integrable_pos` and the deterministic
conclusion of `green_chapman_kolmogorov_ae`
(green-band-mixture-retained-identity;
`runs/KM-PROVE-BRIDGE-INTEGRAL/prompt-prover.md`,
`runs/KM-PROVE-BRIDGE-EXTERIOR/prompt-prover.md`). -/
theorem green_band_fubini
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g d u t y hdt *
        AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt * AppendixC.green g r v d u hrd)
    (a d s t v lo hi y : ℝ) (had : a < d) (hds : d < s) (hst : s < t)
    (hband : lo < hi) :
    let I := Set.Ioo lo hi
    let B := fun u => ∫ z in I, AppendixC.green g a v d z had *
      AppendixC.green g d z s u hds
    (∀ u, IntegrableOn (fun z => AppendixC.green g a v d z had *
      AppendixC.green g d z s u hds) I) ∧
    IntegrableOn (fun z => AppendixC.green g a v d z had *
      AppendixC.green g d z t y (hds.trans hst)) I ∧
    Integrable (fun u => AppendixC.green g s u t y hst * B u) ∧
    (∫ u, AppendixC.green g s u t y hst * B u) =
      ∫ z in I, AppendixC.green g a v d z had *
        AppendixC.green g d z t y (hds.trans hst) := by
  dsimp only
  let I := Set.Ioo lo hi
  let W := fun z => AppendixC.green g a v d z had
  let H := fun z u => AppendixC.green g s u t y hst * AppendixC.green g d z s u hds
  let f := fun p : ℝ × ℝ => W p.1 * H p.1 p.2
  -- Continuity of the field gives joint measurability on the product.
  have hcW : Continuous W := by
    have hf : Continuous (fun z : ℝ => g (⟨(a,v,d,z), had.le⟩, (1 : ℝ))) := by
      apply g.continuous.comp
      fun_prop
    have hh : Continuous (fun z : ℝ => GreensCDRP.heat (d-a) (z-v)) := by
      unfold GreensCDRP.heat
      fun_prop
    exact hh.mul hf
  have hcH : Continuous (fun p : ℝ × ℝ => H p.1 p.2) := by
    have hf : Continuous (fun p : ℝ × ℝ =>
        g (⟨(d,p.1,s,p.2), hds.le⟩, (1 : ℝ))) := by
      apply g.continuous.comp
      fun_prop
    have hh : Continuous (fun p : ℝ × ℝ => GreensCDRP.heat (s-d) (p.2-p.1)) := by
      unfold GreensCDRP.heat
      fun_prop
    have hf' : Continuous (fun p : ℝ × ℝ =>
        g (⟨(s,p.2,t,y), hst.le⟩, (1 : ℝ))) := by
      apply g.continuous.comp
      fun_prop
    have hh' : Continuous (fun p : ℝ × ℝ => GreensCDRP.heat (t-s) (y-p.2)) := by
      unfold GreensCDRP.heat
      fun_prop
    exact (hh'.mul hf').mul (hh.mul hf)
  have hmeas : AEStronglyMeasurable f ((volume.restrict I).prod volume) :=
    ((hcW.comp continuous_fst).mul hcH).aestronglyMeasurable
  have hW (z : ℝ) : 0 ≤ W z := (bridge_green_pos g hg a d had v z).le
  have hH (z u : ℝ) : 0 ≤ H z u := mul_nonneg
    (bridge_green_pos g hg s t hst u y).le (bridge_green_pos g hg d s hds z u).le
  -- CK identifies each inner integral and bounds the restricted product.
  have hinner (z : ℝ) : (∫ u, f (z,u)) =
      W z * AppendixC.green g d z t y (hds.trans hst) := by
    change (∫ u, W z * H z u) = _
    rw [integral_const_mul, ← (hck d z s t y hds hst).2]
  have hint : Integrable f ((volume.restrict I).prod volume) := by
    apply (integrable_prod_iff hmeas).2
    constructor
    · exact Filter.Eventually.of_forall (fun z => (hck d z s t y hds hst).1.const_mul (W z))
    · have heq : (fun z => ∫ u, ‖f (z,u)‖) =
          (fun z => W z * AppendixC.green g d z t y (hds.trans hst)) := by
        funext z
        rw [← hinner z]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun u => Real.norm_of_nonneg (mul_nonneg (hW z) (hH z u)))
      rw [heq]
      exact (green_band_product_integrable_pos g hg a d t v lo hi y had (hds.trans hst) hband).1
  -- Fubini swaps the restricted band and the terminal spatial integral.
  have hleft : (fun u => ∫ z in I, f (z,u)) =
      (fun u => AppendixC.green g s u t y hst *
        ∫ z in I, W z * AppendixC.green g d z s u hds) := by
    funext u
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun z => by dsimp [f, H]; ring)
  refine ⟨fun u => (green_band_product_integrable_pos g hg a d s v lo hi u had hds hband).1,
    (green_band_product_integrable_pos g hg a d t v lo hi y had (hds.trans hst) hband).1, ?_, ?_⟩
  · have h := hint.integral_prod_right
    rw [hleft] at h
    exact h
  · have h := (integral_prod_symm f hint).symm.trans (integral_prod f hint)
    simp_rw [hinner] at h
    rw [hleft] at h
    exact h


/-- A normalized band mixture propagates to the ratio of retained masses, and
this ratio factors into the full Green ratio and retained fractions. Uses
`green_band_fubini`, `green_band_retained_fraction`,
`green_band_product_integrable_pos`, and the deterministic conclusion of
`green_chapman_kolmogorov_ae` (green-band-mixture-retained-identity;
`runs/KM-PROVE-BRIDGE-INTEGRAL/prompt-prover.md`,
`runs/KM-PROVE-BRIDGE-EXTERIOR/prompt-prover.md`). -/
theorem green_band_mixture_retained_identity
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g d u t y hdt *
        AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt * AppendixC.green g r v d u hrd)
    (a d s t v lo hi x y : ℝ) (had : a < d) (hds : d < s) (hst : s < t)
    (hband : lo < hi) :
    let I := Set.Ioo lo hi
    let E := Iᶜ
    let B := fun u => ∫ z in I, AppendixC.green g a v d z had *
      AppendixC.green g d z s u hds
    let Bt := ∫ z in I, AppendixC.green g a v d z had *
      AppendixC.green g d z t y (hds.trans hst)
    let Ds := AppendixC.green g a v s x (had.trans hds)
    let Dt := AppendixC.green g a v t y (had.trans (hds.trans hst))
    let Os := ∫ z in E, AppendixC.green g d z s x hds * AppendixC.green g a v d z had
    let Ot := ∫ z in E, AppendixC.green g d z t y (hds.trans hst) *
      AppendixC.green g a v d z had
    let Fs := 1 - Os / Ds
    let Ft := 1 - Ot / Dt
    (∀ u, IntegrableOn (fun z => AppendixC.green g a v d z had *
      AppendixC.green g d z s u hds) I) ∧
    IntegrableOn (fun z => AppendixC.green g a v d z had *
      AppendixC.green g d z t y (hds.trans hst)) I ∧
    IntegrableOn (fun z => AppendixC.green g d z s x hds *
      AppendixC.green g a v d z had) E ∧
    IntegrableOn (fun z => AppendixC.green g d z t y (hds.trans hst) *
      AppendixC.green g a v d z had) E ∧
    Integrable (fun u => AppendixC.green g s u t y hst * (B u / B x)) ∧
    0 < B x ∧ 0 < Bt ∧ 0 < Ds ∧ 0 < Dt ∧ 0 < Fs ∧ 0 < Ft ∧
    Fs = B x / Ds ∧ Ft = Bt / Dt ∧
    (∫ u, AppendixC.green g s u t y hst * (B u / B x)) = Bt / B x ∧
    Bt / B x = (Dt / Ds) * (Ft / Fs) := by
  dsimp only
  let I := Set.Ioo lo hi
  let B := fun u => ∫ z in I, AppendixC.green g a v d z had *
    AppendixC.green g d z s u hds
  let Bt := ∫ z in I, AppendixC.green g a v d z had *
    AppendixC.green g d z t y (hds.trans hst)
  let Ds := AppendixC.green g a v s x (had.trans hds)
  let Dt := AppendixC.green g a v t y (had.trans (hds.trans hst))
  let Os := ∫ z in Iᶜ, AppendixC.green g d z s x hds * AppendixC.green g a v d z had
  let Ot := ∫ z in Iᶜ, AppendixC.green g d z t y (hds.trans hst) * AppendixC.green g a v d z had
  let Fs := 1 - Os / Ds
  let Ft := 1 - Ot / Dt
  change (∀ u, IntegrableOn (fun z => AppendixC.green g a v d z had *
      AppendixC.green g d z s u hds) I) ∧
    IntegrableOn (fun z => AppendixC.green g a v d z had *
      AppendixC.green g d z t y (hds.trans hst)) I ∧
    IntegrableOn (fun z => AppendixC.green g d z s x hds * AppendixC.green g a v d z had) Iᶜ ∧
    IntegrableOn (fun z => AppendixC.green g d z t y (hds.trans hst) * AppendixC.green g a v d z had) Iᶜ ∧
    Integrable (fun u => AppendixC.green g s u t y hst * (B u / B x)) ∧
    0 < B x ∧ 0 < Bt ∧ 0 < Ds ∧ 0 < Dt ∧ 0 < Fs ∧ 0 < Ft ∧
    Fs = B x / Ds ∧ Ft = Bt / Dt ∧
    (∫ u, AppendixC.green g s u t y hst * (B u / B x)) = Bt / B x ∧
    Bt / B x = (Dt / Ds) * (Ft / Fs)
  -- CK, positivity, and the partition identify both retained fractions.
  have hs := green_band_retained_fraction g hg hck a d s v lo hi x had hds hband
  have ht := green_band_retained_fraction g hg hck a d t v lo hi y had (hds.trans hst) hband
  change IntegrableOn _ I ∧ IntegrableOn _ Iᶜ ∧ 0 < B x ∧ 0 < Ds ∧
    0 < Fs ∧ Fs = B x / Ds at hs
  change IntegrableOn _ I ∧ IntegrableOn _ Iᶜ ∧ 0 < Bt ∧ 0 < Dt ∧
    0 < Ft ∧ Ft = Bt / Dt at ht
  -- Fubini identifies the unnormalized band mixture.
  have hf := green_band_fubini g hg hck a d s t v lo hi y had hds hst hband
  change (∀ u, IntegrableOn (fun z => AppendixC.green g a v d z had * AppendixC.green g d z s u hds) I) ∧
    IntegrableOn (fun z => AppendixC.green g a v d z had * AppendixC.green g d z t y (hds.trans hst)) I ∧
    Integrable (fun u => AppendixC.green g s u t y hst * B u) ∧
    (∫ u, AppendixC.green g s u t y hst * B u) = Bt at hf
  have he (u : ℝ) : AppendixC.green g s u t y hst * (B u / B x) =
      (AppendixC.green g s u t y hst * B u) / B x := by ring
  refine ⟨hf.1, hf.2.1, hs.2.1, ht.2.1, ?_, hs.2.2.1, ht.2.2.1, hs.2.2.2.1, ht.2.2.2.1,
    hs.2.2.2.2.1, ht.2.2.2.2.1, hs.2.2.2.2.2, ht.2.2.2.2.2, ?_, ?_⟩
  · simp_rw [he]
    exact hf.2.2.1.div_const _
  · simp_rw [he]
    rw [integral_div, hf.2.2.2]
  · -- Retained-fraction algebra uses the positive denominators.
    rw [hs.2.2.2.2.2, ht.2.2.2.2.2]
    field_simp [ne_of_gt hs.2.2.1, ne_of_gt hs.2.2.2.1, ne_of_gt ht.2.2.2.1]

end KPZErgodicity
