module

public import KPZErgodicity.Frozen.Main.StaticLimit.StaticInitialDataClass
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import Mathlib.Order.Filter.AtTopBot.Field

/-! Positive spatial dilation of the static class in H `eqn:SHE_drift_cond`. -/

@[expose] public section

namespace KPZHorizon

open Filter MeasureTheory KPZErgodicity KPZErgodicity.AppendixC
open scoped Topology

private theorem limsup_dilate_lt {α γ : Type*} (l : Filter α) (m : Filter γ)
    (d : α → γ) (hd : Tendsto d l m) (u : γ → ℝ) (v : α → ℝ)
    (a b : ℝ) (ha : 0 < a) (hv : ∀ x, v x = u (d x) / a)
    (hu : limsup (fun x => (u x : EReal)) m < (b : EReal)) :
    limsup (fun x => (v x : EReal)) l < ((b / a : ℝ) : EReal) := by
  -- A real threshold works even when the old extended limsup is bottom.
  obtain ⟨c, hc, hcb⟩ := EReal.lt_iff_exists_real_btwn.mp hu
  have he := hd.eventually (eventually_lt_of_limsup_lt hc)
  have hbound : ∀ᶠ x in l, (v x : EReal) ≤ ((c / a : ℝ) : EReal) := by
    filter_upwards [he] with x hx
    apply EReal.coe_le_coe_iff.mpr
    rw [hv x]
    exact (div_lt_div_of_pos_right (EReal.coe_lt_coe_iff.mp hx) ha).le
  exact (limsup_le_of_le (by isBoundedDefault) hbound).trans_lt
    (EReal.coe_lt_coe_iff.mpr (div_lt_div_of_pos_right
      (EReal.coe_lt_coe_iff.mp hcb) ha))

private theorem limsup_dilate_nonpos {α γ : Type*} (l : Filter α) (m : Filter γ)
    (d : α → γ) (hd : Tendsto d l m) (u : γ → ℝ) (v : α → ℝ)
    (a : ℝ) (ha : 0 < a) (hv : ∀ x, v x = u (d x) / a)
    (hu : limsup (fun x => (u x : EReal)) m ≤ 0) :
    limsup (fun x => (v x : EReal)) l ≤ 0 := by
  -- Every positive real upper bound transfers, giving the non-strict zero bound.
  apply (limsup_le_iff').mpr
  intro y hy
  obtain ⟨ε, hε, hεy⟩ := EReal.exists_between_coe_real hy
  have hεpos : 0 < ε := EReal.coe_lt_coe_iff.mp hε
  have he := hd.eventually (eventually_lt_of_limsup_lt
    (hu.trans_lt (show (0 : EReal) < ((ε * a : ℝ) : EReal) from
      EReal.coe_lt_coe_iff.mpr (mul_pos hεpos ha))))
  filter_upwards [he] with x hx
  apply le_trans _ hεy.le
  apply EReal.coe_le_coe_iff.mpr
  rw [hv x, div_le_iff₀ ha]
  exact (EReal.coe_lt_coe_iff.mp hx).le

private theorem staticInitialDataClass_dilate (a : ℝ) (ha : 0 < a)
    (lam : ℝ) (f : ℝ → PositiveReal) (hf : f ∈ staticInitialDataClass lam) :
    (fun x => f (x / a)) ∈ staticInitialDataClass (lam / a) := by
  rcases hf with ⟨hmeas, hlocal, hpos, hneg, hzero⟩
  have hane : a ≠ 0 := ne_of_gt ha
  -- Division by a positive number maps both signed rays into themselves.
  let p : PositiveReal → PositiveReal := fun x => ⟨x.1 / a, div_pos x.2 ha⟩
  let n : NegativeReal → NegativeReal := fun x => ⟨x.1 / a,
    div_neg_of_neg_of_pos x.2 ha⟩
  have hp : Tendsto p positiveInfinity positiveInfinity := by
    apply tendsto_comap_iff.mpr
    exact (tendsto_comap : Tendsto (fun x : PositiveReal => (x : ℝ))
      positiveInfinity atTop).atTop_div_const ha
  have hn : Tendsto n negativeInfinity negativeInfinity := by
    apply tendsto_comap_iff.mpr
    exact (tendsto_comap : Tendsto (fun x : NegativeReal => (x : ℝ))
      negativeInfinity atBot).atBot_div_const ha
  -- The normalized logarithm is the old one at x/a, divided once more by a.
  have hright (x : PositiveReal) :
      Real.log (f ((x : ℝ) / a) : ℝ) / (x : ℝ) =
        (Real.log (f (p x) : ℝ) / (p x : ℝ)) / a := by
    dsimp [p]
    field_simp
  have habs (x : ℝ) : |x / a| = |x| / a := by
    rw [abs_div, abs_of_pos ha]
  have hleft (x : NegativeReal) :
      Real.log (f ((x : ℝ) / a) : ℝ) / |(x : ℝ)| =
        (Real.log (f (n x) : ℝ) / |(n x : ℝ)|) / a := by
    dsimp [n]
    rw [habs]
    field_simp
  refine ⟨hmeas.comp (measurable_id.div_const a), ?_, ?_, ?_, ?_⟩
  · -- Pull each compact upper bound back from the compact image under division.
    intro K hK
    obtain ⟨M, hM⟩ := hlocal ((fun x : ℝ => x / a) '' K)
      (hK.image (continuous_id.div_const a))
    exact ⟨M, fun x hx => hM (x / a) ⟨x, hx, rfl⟩⟩
  · intro hl
    obtain ⟨hopp, hlim⟩ := hpos ((div_pos_iff_of_pos_right ha).mp hl)
    constructor
    · exact limsup_dilate_lt _ _ n hn _ _ a lam ha hleft hopp
    · have ht := (hlim.comp hp).div_const a
      exact ht.congr' (Eventually.of_forall (fun x => (hright x).symm))
  · intro hl
    have hlamneg : lam < 0 := by
      have h := (div_lt_iff₀ ha).mp hl
      simpa only [zero_mul] using h
    obtain ⟨hlim, hopp⟩ := hneg hlamneg
    have hlam : |lam / a| = |lam| / a := habs lam
    constructor
    · rw [hlam]
      have ht := (hlim.comp hn).div_const a
      exact ht.congr' (Eventually.of_forall (fun x => (hleft x).symm))
    · rw [hlam]
      exact limsup_dilate_lt _ _ p hp _ _ a |lam| ha hright hopp
  · intro hl
    have hz := hzero ((div_eq_zero_iff).mp hl |>.resolve_right hane)
    -- The absolute-value comap defining G3 is preserved by the same dilation.
    let z : {x : ℝ // x ≠ 0} → {x : ℝ // x ≠ 0} := fun x =>
      ⟨x.1 / a, div_ne_zero x.2 hane⟩
    let l : Filter {x : ℝ // x ≠ 0} := comap (fun x => |(x : ℝ)|) atTop
    have hzmap : Tendsto z l l := by
      apply tendsto_comap_iff.mpr
      have ht := (tendsto_comap : Tendsto (fun x : {x : ℝ // x ≠ 0} => |(x : ℝ)|)
        l atTop).atTop_div_const ha
      simpa only [Function.comp_def, z, habs] using ht
    apply limsup_dilate_nonpos l l z hzmap _ _ a ha _ hz
    intro x
    dsimp [z]
    rw [habs]
    field_simp

/-- H `eqn:SHE_drift_cond` under `Zbeq` (KH-E31, KH-E33): dilation by
`beta^2` preserves the full static class and divides its direction by `beta^2`. -/
theorem she_static_initial_data_scale_impl (β : PathLaws.Queues.PositiveTemperature)
    (lam : ℝ) (f : ℝ → PositiveReal) (hf : f ∈ staticInitialDataClass lam) :
    (fun x => f (x / β.1 ^ 2)) ∈ staticInitialDataClass (lam / β.1 ^ 2) := by
  exact staticInitialDataClass_dilate (β.1 ^ 2) (sq_pos_of_pos β.2) lam f hf

end KPZHorizon
