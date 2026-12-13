module

public import KPZErgodicity.Main.Busemann.GreenRealLimit

/-! Compact control for finite-source Green ratios (`cor:what->w`, `eq:buslimhat`). -/

@[expose] public section

open MeasureTheory
namespace KPZErgodicity

private theorem recovery_green_pos (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t : ℝ) (hst : s < t) (u x : ℝ) :
    0 < AppendixC.green g s u t x hst := by
  have h := hg 1 (by decide) s t hst 1 (fun _ => x) (fun _ => u)
    (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
    (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
  change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
    AppendixC.green g s u t x hst)) at h
  rw [Matrix.det_fin_one] at h
  exact h

/-- Finite-source ratios are bounded by their endpoint ratios on a compact interval,
using `green_ratio_interpolation_left` and `green_ratio_interpolation_right`
(`cor:what->w`, `eq:buslimhat`). -/
theorem green_ratio_compact_endpoint_bound
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (a v d r y : ℝ) (had : a < d) (hdr : d < r),
      Integrable (fun z : ℝ => AppendixC.green g d z r y hdr *
        AppendixC.green g a v d z had) ∧
      AppendixC.green g a v r y (had.trans hdr) =
        ∫ z : ℝ, AppendixC.green g d z r y hdr * AppendixC.green g a v d z had)
    (d r l h : ℝ) (hdr : d < r) (hlh : l ≤ h)
    (a v w : ℝ) (had : a < d) (hw : w ∈ Set.Icc l h) :
    AppendixC.green g a v r w (had.trans hdr) / AppendixC.green g d 0 r w hdr ≤
      AppendixC.green g a v r l (had.trans hdr) / AppendixC.green g d 0 r l hdr +
      AppendixC.green g a v r h (had.trans hdr) / AppendixC.green g d 0 r h hdr := by
  let F := fun z q => AppendixC.green g d z r q hdr / AppendixC.green g d 0 r q hdr
  let f := fun q z => F z q * AppendixC.green g a v d z had
  have hwleft : l ≤ w := (le_min_iff.mpr ⟨hw.1, hlh⟩).trans (min_le_left w h)
  have hf (q : ℝ) : Integrable (f q) := by
    dsimp only [f, F]
    have hi := (hck a v d r q had hdr).1.div_const (AppendixC.green g d 0 r q hdr)
    convert hi using 1
    ext z
    ring
  have hidentity (q : ℝ) : (∫ z, f q z) =
      AppendixC.green g a v r q (had.trans hdr) / AppendixC.green g d 0 r q hdr := by
    dsimp only [f, F]
    have he : (fun z => AppendixC.green g d z r q hdr / AppendixC.green g d 0 r q hdr *
        AppendixC.green g a v d z had) = (fun z =>
        (AppendixC.green g d z r q hdr * AppendixC.green g a v d z had) /
          AppendixC.green g d 0 r q hdr) := by ext z; ring
    rw [he, integral_div, ← (hck a v d r q had hdr).2]
  -- Rank-two positivity controls each intermediate ratio by the appropriate endpoint.
  have hcompare (z : ℝ) : F z w ≤ F z l + F z h := by
    have hp (q : ℝ) : 0 ≤ F z q :=
      (div_pos (recovery_green_pos g hg d r hdr z q)
        (recovery_green_pos g hg d r hdr 0 q)).le
    rcases le_total z 0 with hz | hz
    · have hm : F z w ≤ F z l := by
        rcases eq_or_lt_of_le hwleft with he | he
        · rw [← he]
        · have hi := (green_ratio_interpolation_left g hg d r hdr z (l - 1) l w hz
            (by linarith) he).1
          dsimp only at hi
          linarith only [hi]
      linarith only [hm, hp h]
    · have hm : F z w ≤ F z h := by
        rcases eq_or_lt_of_le hw.2 with he | he
        · rw [he]
        · have hi := (green_ratio_interpolation_right g hg d r hdr z w h (h + 1) hz he
            (by linarith)).1
          dsimp only at hi
          linarith only [hi]
      linarith only [hm, hp l]
  -- CK provides integrability on the full line, including the boundary z = 0.
  have hle : ∀ᵐ z : ℝ, f w z ≤ f l z + f h z := by
    filter_upwards with z
    have hp := (recovery_green_pos g hg a d had v z).le
    have hc := mul_le_mul_of_nonneg_right (hcompare z) hp
    dsimp only [f] at ⊢
    nlinarith only [hc]
  have hi := integral_mono_ae (hf w) ((hf l).add (hf h)) hle
  change (∫ z, f w z) ≤ ∫ z, (f l z + f h z) at hi
  rw [integral_add (hf l) (hf h), hidentity, hidentity, hidentity] at hi
  exact hi

/-- Compact continuity converts `green_ratio_compact_endpoint_bound` into a bound
with one constant independent of the source (`cor:what->w`, `eq:buslimhat`). -/
theorem green_compact_endpoint_bound
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (a v d r y : ℝ) (had : a < d) (hdr : d < r),
      Integrable (fun z : ℝ => AppendixC.green g d z r y hdr *
        AppendixC.green g a v d z had) ∧
      AppendixC.green g a v r y (had.trans hdr) =
        ∫ z : ℝ, AppendixC.green g d z r y hdr * AppendixC.green g a v d z had)
    (d r l h : ℝ) (hdr : d < r) (hlh : l ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a v w : ℝ) (had : a < d), w ∈ Set.Icc l h →
      AppendixC.green g a v r w (had.trans hdr) ≤ C *
        (AppendixC.green g a v r l (had.trans hdr) +
          AppendixC.green g a v r h (had.trans hdr)) := by
  let K := fun q => AppendixC.green g d 0 r q hdr
  have hc : Continuous K := by
    have hfield : Continuous (fun q : ℝ =>
        g (⟨(d, 0, r, q), hdr.le⟩, (1 : ℝ))) := by
      apply g.continuous.comp
      fun_prop
    have hheat : Continuous (fun q : ℝ => GreensCDRP.heat (r - d) (q - 0)) := by
      unfold GreensCDRP.heat
      fun_prop
    exact hheat.mul hfield
  obtain ⟨M, hM⟩ := (isCompact_Icc.bddAbove_image
    (f := K) (K := Set.Icc l h) hc.continuousOn)
  let D := max (K l)⁻¹ (K h)⁻¹
  have hD : 0 < D := lt_of_lt_of_le
    (inv_pos.mpr (recovery_green_pos g hg d r hdr 0 l)) (le_max_left _ _)
  refine ⟨max M 1 * D, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hD, ?_⟩
  intro a v w had hw
  have hk : K w ≤ max M 1 := le_trans (hM ⟨w, hw, rfl⟩) (le_max_left _ _)
  have hpw : 0 < K w := recovery_green_pos g hg d r hdr 0 w
  have hpl : 0 ≤ AppendixC.green g a v r l (had.trans hdr) :=
    (recovery_green_pos g hg a r (had.trans hdr) v l).le
  have hph : 0 ≤ AppendixC.green g a v r h (had.trans hdr) :=
    (recovery_green_pos g hg a r (had.trans hdr) v h).le
  have hb := green_ratio_compact_endpoint_bound g hg hck d r l h hdr hlh a v w had hw
  change AppendixC.green g a v r w (had.trans hdr) / K w ≤
    AppendixC.green g a v r l (had.trans hdr) / K l +
      AppendixC.green g a v r h (had.trans hdr) / K h at hb
  have hdl : (K l)⁻¹ ≤ D := le_max_left _ _
  have hdh : (K h)⁻¹ ≤ D := le_max_right _ _
  have hr : AppendixC.green g a v r l (had.trans hdr) / K l +
      AppendixC.green g a v r h (had.trans hdr) / K h ≤
      D * (AppendixC.green g a v r l (had.trans hdr) +
        AppendixC.green g a v r h (had.trans hdr)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_left hdl hpl, mul_le_mul_of_nonneg_left hdh hph]
  have hs := (div_le_iff₀ hpw).mp (hb.trans hr)
  have ht := mul_le_mul_of_nonneg_right hk (mul_nonneg hD.le (add_nonneg hpl hph))
  nlinarith only [hs, ht]

end KPZErgodicity
end
