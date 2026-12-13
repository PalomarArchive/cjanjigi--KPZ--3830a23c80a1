module

public import KPZErgodicity.Main.Busemann.GreenShearTransfer

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity

private theorem band_green_pos (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t : ℝ) (hst : s < t) (u x : ℝ) :
    0 < AppendixC.green g s u t x hst := by
  have h := hg 1 (by decide) s t hst 1 (fun _ => x) (fun _ => u)
    (by intro i j hij; have he : i = j := Subsingleton.elim _ _
        exact (ne_of_lt hij he).elim)
    (by intro i j hij; have he : i = j := Subsingleton.elim _ _
        exact (ne_of_lt hij he).elim)
  change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
    AppendixC.green g s u t x hst)) at h
  rw [Matrix.det_fin_one] at h
  exact h


-- The continuous field and heat kernel give continuous spatial evaluations.
private theorem band_green_continuous (g : GreensCDRP.NormalizedGreenFunction)
    (r t : ℝ) (hrt : r < t) (v : ℝ) :
    Continuous (fun z => AppendixC.green g r v t z hrt) ∧
    Continuous (fun z => AppendixC.green g r z t v hrt) := by
  constructor
  · have hf : Continuous (fun z : ℝ => g (⟨(r, v, t, z), hrt.le⟩, (1 : ℝ))) := by
      apply g.continuous.comp
      fun_prop
    have hh : Continuous (fun z : ℝ => GreensCDRP.heat (t - r) (z - v)) := by
      unfold GreensCDRP.heat
      fun_prop
    exact hh.mul hf
  · have hf : Continuous (fun z : ℝ => g (⟨(r, z, t, v), hrt.le⟩, (1 : ℝ))) := by
      apply g.continuous.comp
      fun_prop
    have hh : Continuous (fun z : ℝ => GreensCDRP.heat (t - r) (v - z)) := by
      unfold GreensCDRP.heat
      fun_prop
    exact hh.mul hf

/-- The Green product is integrable and has positive mass on an open band,
using `GreensCDRP.NormalizedGreenFunction` and
`GreensCDRP.HasStrictlyTotallyPositiveGreenFunction`
(`green-band-mixture-comparison`). -/
theorem green_band_product_integrable_pos
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (a d s v lo hi u : ℝ) (had : a < d) (hds : d < s) (hband : lo < hi) :
    IntegrableOn (fun z => AppendixC.green g a v d z had *
      AppendixC.green g d z s u hds) (Set.Ioo lo hi) ∧
    0 < ∫ z in Set.Ioo lo hi, AppendixC.green g a v d z had *
      AppendixC.green g d z s u hds := by
  let f := fun z => AppendixC.green g a v d z had * AppendixC.green g d z s u hds
  have hc : Continuous f := (band_green_continuous g a d had v).1.mul
    (band_green_continuous g d s hds u).2
  have hi : IntegrableOn f (Set.Ioo lo hi) :=
    hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hp : ∀ z, 0 < f z := fun z => mul_pos
    (band_green_pos g hg a d had v z) (band_green_pos g hg d s hds z u)
  refine ⟨hi, ?_⟩
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun z => (hp z).le)) hi).2
  have hs : Function.support f = Set.univ := by
    ext z
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (hp z)
  rw [hs, Set.univ_inter, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hband)

-- Rank two supplies the strict crossing inequality.
private theorem band_green_minor (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t : ℝ) (hst : s < t) (u v x y : ℝ) (huv : u < v) (hxy : x < y) :
    AppendixC.green g s u t y hst * AppendixC.green g s v t x hst <
      AppendixC.green g s u t x hst * AppendixC.green g s v t y hst := by
  have h := hg 2 (by decide) s t hst 1 ![x,y] ![u,v]
    (strictMono_vecEmpty.vecCons hxy) (strictMono_vecEmpty.vecCons huv)
  change 0 < Matrix.det (Matrix.of (fun (i j : Fin 2) =>
    AppendixC.green g s (![u,v] i) t (![x,y] j) hst)) at h
  rw [Matrix.det_fin_two] at h
  change 0 < AppendixC.green g s u t x hst * AppendixC.green g s v t y hst -
    AppendixC.green g s u t y hst * AppendixC.green g s v t x hst at h
  exact sub_pos.mp h

-- Rank two makes the ratio for two ordered sources strictly increasing.
private theorem band_green_ratio_strictMono (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t : ℝ) (hst : s < t) (u v : ℝ) (huv : u < v) :
    StrictMono (fun x => AppendixC.green g s v t x hst /
      AppendixC.green g s u t x hst) := by
  intro x y hxy
  apply (div_lt_div_iff₀ (band_green_pos g hg s t hst u x)
    (band_green_pos g hg s t hst u y)).2
  have h := band_green_minor g hg s t hst u v x y huv hxy
  nlinarith only [h]

-- Crossing orders normalized profiles on either side of their common base point.
private theorem band_profile_crossing (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (r s z w x u : ℝ) (hrs : r < s) (hzw : z ≤ w) :
    (x ≤ u → AppendixC.green g r z s u hrs / AppendixC.green g r z s x hrs ≤
      AppendixC.green g r w s u hrs / AppendixC.green g r w s x hrs) ∧
    (u ≤ x → AppendixC.green g r w s u hrs / AppendixC.green g r w s x hrs ≤
      AppendixC.green g r z s u hrs / AppendixC.green g r z s x hrs) := by
  rcases hzw.eq_or_lt with rfl | hzw
  · exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  constructor
  · intro hxu
    rcases hxu.eq_or_lt with rfl | hxu
    · simp only [div_self (ne_of_gt (band_green_pos g hg r s hrs z x)),
        div_self (ne_of_gt (band_green_pos g hg r s hrs w x)), le_refl]
    · apply (div_le_div_iff₀ (band_green_pos g hg r s hrs z x)
        (band_green_pos g hg r s hrs w x)).2
      have h := band_green_minor g hg r s hrs z w x u hzw hxu
      nlinarith only [h]
  · intro hux
    rcases hux.eq_or_lt with rfl | hux
    · simp only [div_self (ne_of_gt (band_green_pos g hg r s hrs z u)),
        div_self (ne_of_gt (band_green_pos g hg r s hrs w u)), le_refl]
    · apply (div_le_div_iff₀ (band_green_pos g hg r s hrs w x)
        (band_green_pos g hg r s hrs z x)).2
      have h := band_green_minor g hg r s hrs z w u x hzw hux
      nlinarith only [h]

-- The upper-to-lower normalized profile ratio is monotone in terminal space.
private theorem band_profile_ratio_monotone (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (r s z w x : ℝ) (hrs : r < s) (hzw : z ≤ w) :
    Monotone (fun u =>
      (AppendixC.green g r w s u hrs / AppendixC.green g r w s x hrs) /
      (AppendixC.green g r z s u hrs / AppendixC.green g r z s x hrs)) := by
  rcases hzw.eq_or_lt with rfl | hzw
  · intro a b hab
    have ha : AppendixC.green g r z s a hrs / AppendixC.green g r z s x hrs ≠ 0 :=
      ne_of_gt (div_pos (band_green_pos g hg r s hrs z a)
        (band_green_pos g hg r s hrs z x))
    have hb : AppendixC.green g r z s b hrs / AppendixC.green g r z s x hrs ≠ 0 :=
      ne_of_gt (div_pos (band_green_pos g hg r s hrs z b)
        (band_green_pos g hg r s hrs z x))
    simp only [div_self ha, div_self hb, le_refl]
  · intro a b hab
    have hm := (band_green_ratio_strictMono g hg r s hrs z w hzw).monotone hab
    have hc : 0 ≤ AppendixC.green g r z s x hrs / AppendixC.green g r w s x hrs :=
      le_of_lt (div_pos (band_green_pos g hg r s hrs z x)
        (band_green_pos g hg r s hrs w x))
    have he (u : ℝ) :
        (AppendixC.green g r w s u hrs / AppendixC.green g r w s x hrs) /
        (AppendixC.green g r z s u hrs / AppendixC.green g r z s x hrs) =
        (AppendixC.green g r w s u hrs / AppendixC.green g r z s u hrs) *
        (AppendixC.green g r z s x hrs / AppendixC.green g r w s x hrs) := by
      field_simp
    dsimp only
    rw [he a, he b]
    exact mul_le_mul_of_nonneg_right hm hc

/-- Band mixture comparison from `GreensCDRP.HasStrictlyTotallyPositiveGreenFunction`
and the continuous `GreensCDRP.NormalizedGreenFunction`
(`green-band-mixture-comparison`). -/
theorem green_band_mixture_comparison
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (a d s v lo hi x : ℝ) (had : a < d) (hds : d < s) (hband : lo < hi) :
    let K := fun z u => AppendixC.green g d z s u hds
    let W := fun z => AppendixC.green g a v d z had
    let I := Set.Ioo lo hi
    let B := fun u => ∫ z in I, W z * K z u
    let P := fun z u => K z u / K z x
    let M := fun u => B u / B x
    (∀ u, IntegrableOn (fun z => W z * K z u) I) ∧
    0 < B x ∧
    (∀ u, 0 < M u) ∧
    (∀ u, x ≤ u → P lo u ≤ M u ∧ M u ≤ P hi u) ∧
    (∀ u, u ≤ x → P hi u ≤ M u ∧ M u ≤ P lo u) ∧
    Monotone (fun u => P hi u / P lo u) ∧
    (∀ u, |M u - P lo u| ≤ |P hi u - P lo u|) := by
  dsimp only
  let K := fun z u => AppendixC.green g d z s u hds
  let W := fun z => AppendixC.green g a v d z had
  let I := Set.Ioo lo hi
  let B := fun u => ∫ z in I, W z * K z u
  let P := fun z u => K z u / K z x
  let M := fun u => B u / B x
  change (∀ u, IntegrableOn (fun z => W z * K z u) I) ∧ 0 < B x ∧
    (∀ u, 0 < M u) ∧
    (∀ u, x ≤ u → P lo u ≤ M u ∧ M u ≤ P hi u) ∧
    (∀ u, u ≤ x → P hi u ≤ M u ∧ M u ≤ P lo u) ∧
    Monotone (fun u => P hi u / P lo u) ∧
    (∀ u, |M u - P lo u| ≤ |P hi u - P lo u|)
  -- Compact-band continuity and positivity give the normalizer.
  have hint (u : ℝ) : IntegrableOn (fun z => W z * K z u) I :=
    (green_band_product_integrable_pos g hg a d s v lo hi u had hds hband).1
  have hb (u : ℝ) : 0 < B u :=
    (green_band_product_integrable_pos g hg a d s v lo hi u had hds hband).2
  -- Integrate a profile comparison against the positive base weight.
  have hcompare (u c : ℝ) (hc : ∀ z ∈ I, P z u ≤ c) : M u ≤ c := by
    apply (div_le_iff₀ (hb x)).2
    have hpoint : ∀ z ∈ I, W z * K z u ≤ c * (W z * K z x) := by
      intro z hz
      have hk : 0 < K z x := band_green_pos g hg d s hds z x
      have hw : 0 ≤ W z := (band_green_pos g hg a d had v z).le
      have hh := (div_le_iff₀ hk).1 (hc z hz)
      nlinarith only [mul_le_mul_of_nonneg_left hh hw]
    have h := integral_mono_ae (hint u) ((hint x).const_mul c)
      (ae_restrict_of_forall_mem measurableSet_Ioo hpoint)
    simpa only [integral_const_mul] using h
  have hcompare' (u c : ℝ) (hc : ∀ z ∈ I, c ≤ P z u) : c ≤ M u := by
    apply (le_div_iff₀ (hb x)).2
    have hpoint : ∀ z ∈ I, c * (W z * K z x) ≤ W z * K z u := by
      intro z hz
      have hk : 0 < K z x := band_green_pos g hg d s hds z x
      have hw : 0 ≤ W z := (band_green_pos g hg a d had v z).le
      have hh := (le_div_iff₀ hk).1 (hc z hz)
      nlinarith only [mul_le_mul_of_nonneg_left hh hw]
    have h := integral_mono_ae ((hint x).const_mul c) (hint u)
      (ae_restrict_of_forall_mem measurableSet_Ioo hpoint)
    simpa only [integral_const_mul] using h
  -- Rank-two crossing supplies both orientations on the band.
  have hright (u : ℝ) (hxu : x ≤ u) : P lo u ≤ M u ∧ M u ≤ P hi u := by
    constructor
    · apply hcompare'
      intro z hz
      exact (band_profile_crossing g hg d s lo z x u hds hz.1.le).1 hxu
    · apply hcompare
      intro z hz
      exact (band_profile_crossing g hg d s z hi x u hds hz.2.le).1 hxu
  have hleft (u : ℝ) (hux : u ≤ x) : P hi u ≤ M u ∧ M u ≤ P lo u := by
    constructor
    · apply hcompare'
      intro z hz
      exact (band_profile_crossing g hg d s z hi x u hds hz.2.le).2 hux
    · apply hcompare
      intro z hz
      exact (band_profile_crossing g hg d s lo z x u hds hz.1.le).2 hux
  refine ⟨hint, hb x, (fun u => div_pos (hb u) (hb x)), hright, hleft,
    band_profile_ratio_monotone g hg d s lo hi x hds hband.le, ?_⟩
  -- The oriented brackets give the absolute comparison.
  intro u
  rcases le_total x u with hxu | hux
  · obtain ⟨hl, hh⟩ := hright u hxu
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨hl, hh⟩ := hleft u hux
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

end KPZErgodicity
