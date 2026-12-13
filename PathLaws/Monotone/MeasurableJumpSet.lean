module

public import PathLaws.Monotone.MeasurableJumpCode

/-! # Measurable jump-set comparisons

Countability, equality, and density for H `thm:jumps_every_edge` (KH-E5).
Equality tests each coded point's exact membership in the other code's image.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace PathLaws.Monotone.MeasurableJumps

/-- The strict rational crossings enumerate every jump, giving the countability
needed for H `thm:jumps_every_edge` (KH-E5). -/
theorem jumpSet_countable (F : MonotoneCadlagPath) : (jumpSet F.1).Countable := by
  -- Embed the jump set in the countable range of the rational code.
  have hcount := (countable_range (rationalJumpCode F)).preimage Sum.inl_injective
  apply hcount.mono
  intro t ht
  obtain ⟨q, hq⟩ := (mem_jumpSet_iff_code F t).mp ht
  exact ⟨q, hq⟩

private theorem jumpSet_subset_iff (F G : MonotoneCadlagPath) :
    jumpSet F.1 ⊆ jumpSet G.1 ↔
      ∀ q : ℚ, rationalJumpCode F q ≠ Sum.inr () →
        ∃ r : ℚ, rationalJumpCode G r = rationalJumpCode F q := by
  constructor
  · intro h q
    cases hq : rationalJumpCode F q with
    | inl t =>
      intro _
      obtain ⟨r, hr⟩ := (mem_jumpSet_iff_code G t).mp
        (h ((mem_jumpSet_iff_code F t).mpr ⟨q, hq⟩))
      exact ⟨r, hr⟩
    | inr u =>
      intro hne
      cases u
      exact False.elim (hne rfl)
  · intro h t ht
    obtain ⟨q, hq⟩ := (mem_jumpSet_iff_code F t).mp ht
    have hne : rationalJumpCode F q ≠ Sum.inr () := by
      rw [hq]
      exact Sum.inl_ne_inr
    obtain ⟨r, hr⟩ := h q hne
    exact (mem_jumpSet_iff_code G t).mpr ⟨r, hr.trans hq⟩

private theorem measurable_sum_eq {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → ℝ ⊕ Unit} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => f x = g x) := by
  -- Embed optional real times in the extended reals to compare them measurably.
  let e : ℝ ⊕ Unit → EReal := Sum.elim (fun t => (t : EReal)) (fun _ => ⊤)
  have he : Measurable e := measurable_coe_real_ereal.sumElim measurable_const
  have hinj : Function.Injective e := by
    intro x y h
    cases x with
    | inl s =>
      cases y with
      | inl t => exact congrArg Sum.inl (EReal.coe_injective h)
      | inr u => exact False.elim (EReal.coe_ne_top s h)
    | inr u =>
      cases y with
      | inl t => exact False.elim (EReal.coe_ne_top t h.symm)
      | inr v => exact congrArg Sum.inr (Subsingleton.elim u v)
  have hm := (he.comp hf).eq (he.comp hg)
  simpa only [Function.comp_apply, hinj.eq_iff] using hm

private theorem measurable_jumpSet_subset :
    Measurable (fun p : MonotoneCadlagPath × MonotoneCadlagPath =>
      jumpSet p.1.1 ⊆ jumpSet p.2.1) := by
  -- Countably many exact code-image membership tests express set inclusion.
  simp_rw [jumpSet_subset_iff]
  apply Measurable.forall
  intro q
  have hf : Measurable (fun p : MonotoneCadlagPath × MonotoneCadlagPath =>
      rationalJumpCode p.1 q) :=
    ((measurable_pi_apply q).comp measurable_rationalJumpCode).comp measurable_fst
  apply Measurable.imp (measurable_sum_eq hf measurable_const).not
  apply Measurable.exists
  intro r
  exact measurable_sum_eq
    (((measurable_pi_apply r).comp measurable_rationalJumpCode).comp measurable_snd) hf

/-- Equality of full jump sets is measurable for the law transfer in
H `thm:jumps_every_edge`, with repair KH-E5. -/
theorem measurableSet_jumpSet_eq :
    MeasurableSet {p : MonotoneCadlagPath × MonotoneCadlagPath |
      jumpSet p.1.1 = jumpSet p.2.1} := by
  -- Test both inclusions, retaining exact membership rather than just interval hits.
  have hm := measurable_jumpSet_subset.and (measurable_jumpSet_subset.comp measurable_swap)
  simpa only [subset_antisymm_iff, Function.comp_apply, Prod.swap] using hm.setOf

private theorem dense_jumpSet_iff (F : MonotoneCadlagPath) :
    Dense (jumpSet F.1) ↔ ∀ a b : ℚ, a < b →
      ∃ q : ℚ, rationalJumpCode F q ∈ Sum.inl '' Ioo (a : ℝ) (b : ℝ) := by
  constructor
  · intro h a b hab
    obtain ⟨t, ht, hat, htb⟩ := h.exists_between (by exact_mod_cast hab : (a : ℝ) < b)
    obtain ⟨q, hq⟩ := (mem_jumpSet_iff_code F t).mp ht
    exact ⟨q, t, ⟨hat, htb⟩, hq.symm⟩
  · intro h
    apply dense_iff_exists_between.mpr
    intro x y hxy
    -- Every real open interval contains a rational open interval.
    obtain ⟨a, hxa, hay⟩ := exists_rat_btwn hxy
    obtain ⟨b, hab, hby⟩ := exists_rat_btwn hay
    obtain ⟨q, t, ht, hq⟩ := h a b (by exact_mod_cast hab)
    refine ⟨t, (mem_jumpSet_iff_code F t).mpr ⟨q, hq.symm⟩,
      hxa.trans ht.1, ht.2.trans hby⟩

/-- Density of the jump set is measurable by the rational interval basis,
as required for H `thm:jumps_every_edge` (KH-E5). -/
theorem measurableSet_dense_jumpSet :
    MeasurableSet {F : MonotoneCadlagPath | Dense (jumpSet F.1)} := by
  -- Hitting a rational interval is a countable union over the rational code.
  simp_rw [dense_jumpSet_iff]
  apply Measurable.setOf
  apply Measurable.forall
  intro a
  apply Measurable.forall
  intro b
  apply Measurable.imp measurable_const
  apply Measurable.exists
  intro q
  exact ((measurableSet_Ioo.inl_image).preimage
    ((measurable_pi_apply q).comp measurable_rationalJumpCode)).mem

end PathLaws.Monotone.MeasurableJumps

end
