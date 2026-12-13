module

public import PathLaws.Polymer.OCY.TodaRowLinkC12ForwardIdentities

@[expose] public section

/-! # Endpoint reflection for backward tests -/

open Set
open scoped ContDiff

namespace PathLaws.Polymer.OCY

/-- Reflection of a right derivative gives a two-sided derivative at the lower
endpoint, by `HasDerivWithinAt.comp` and `HasDerivWithinAt.union`. -/
theorem hasDerivAt_reflect_zero {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivWithinAt f a (Ici 0) 0) :
    HasDerivAt (fun t => if t < 0 then 2 * f 0 - f (-t) else f t) a 0 := by
  -- Reflect the right derivative onto the left half-line.
  have hcomp : HasDerivWithinAt (fun t => f (-t)) (-a) (Iic 0) 0 := by
    have h := hf.comp_of_eq 0 ((hasDerivAt_id 0).neg.hasDerivWithinAt)
      (show MapsTo (fun t : ℝ => -t) (Iic 0) (Ici 0) by
        intro t ht
        exact neg_nonneg.mpr ht) (by simp)
    simpa only [neg_zero, Function.comp_def, Pi.neg_apply, mul_neg, mul_one] using h
  have hleft : HasDerivWithinAt (fun t => if t < 0 then 2 * f 0 - f (-t) else f t)
      a (Iic 0) 0 := by
    have h := hcomp.const_sub (2 * f 0)
    have h' : HasDerivWithinAt (fun t => 2 * f 0 - f (-t)) a (Iic 0) 0 := by
      simpa only [zero_sub, neg_neg] using h
    apply h'.congr_of_mem _ (by simp)
    intro t ht
    by_cases hlt : t < 0
    · simp only [hlt, ite_true]
    · have : t = 0 := le_antisymm ht (le_of_not_gt hlt)
      subst t
      simp only [lt_self_iff_false, ite_false, neg_zero]
      ring
  -- The original right derivative agrees at the junction.
  have hright : HasDerivWithinAt (fun t => if t < 0 then 2 * f 0 - f (-t) else f t)
      a (Ici 0) 0 := by
    apply hf.congr_of_mem _ (by simp)
    intro t ht
    simp only [not_lt.mpr ht, ite_false]
  have h := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h


/-- Reflection of a left derivative gives a two-sided derivative at the upper
endpoint, by `HasDerivWithinAt.comp` and `HasDerivWithinAt.union`. -/
theorem hasDerivAt_reflect_upper {f : ℝ → ℝ} {a T : ℝ}
    (hf : HasDerivWithinAt f a (Iic T) T) :
    HasDerivAt (fun t => if T < t then 2 * f T - f (2 * T - t) else f t) a T := by
  -- Reflect the left derivative onto the right half-line.
  have hcomp : HasDerivWithinAt (fun t => f (2 * T - t)) (-a) (Ici T) T := by
    have h := hf.comp_of_eq T ((hasDerivAt_id T).const_sub (2 * T)).hasDerivWithinAt
      (show MapsTo (fun t : ℝ => 2 * T - t) (Ici T) (Iic T) by
        intro t ht
        change T ≤ t at ht
        change 2 * T - t ≤ T
        linarith) (by simp only [id_eq]; ring)
    simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using h
  have hright : HasDerivWithinAt
      (fun t => if T < t then 2 * f T - f (2 * T - t) else f t) a (Ici T) T := by
    have h := hcomp.const_sub (2 * f T)
    have h' : HasDerivWithinAt (fun t => 2 * f T - f (2 * T - t)) a (Ici T) T := by
      simpa only [neg_neg] using h
    apply h'.congr_of_mem _ (by simp)
    intro t ht
    by_cases hlt : T < t
    · simp only [hlt, ite_true]
    · have : t = T := le_antisymm (le_of_not_gt hlt) ht
      subst t
      simp only [lt_self_iff_false, ite_false]
      have heq : 2 * T - T = T := by ring
      rw [heq]
      ring
  -- The original left derivative agrees at the junction.
  have hleft : HasDerivWithinAt
      (fun t => if T < t then 2 * f T - f (2 * T - t) else f t) a (Iic T) T := by
    apply hf.congr_of_mem _ (by simp)
    intro t ht
    simp only [not_lt.mpr ht, ite_false]
  have h := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h


/-- A smooth time cutoff for the reflected strip, from `ContDiffBump.contDiff`
and `ContDiffBump.one_of_mem_closedBall`. -/
theorem exists_reflection_time_cutoff {T : ℝ} (hT : 0 < T) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ t ∈ Icc 0 T, χ t = 1) ∧
      (∀ t ∉ Ioo (-T) (2 * T), χ t = 0) := by
  -- A bump centered at T/2 is one on the strip and supported well inside its reflection.
  let b : ContDiffBump (T / 2) := ⟨T / 2, T, by linarith, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, ?_⟩
  · intro t ht
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |t - T / 2| ≤ T / 2
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · intro t ht
    apply b.zero_of_le_dist
    rw [Real.dist_eq]
    change T ≤ |t - T / 2|
    have h : t ≤ -T ∨ 2 * T ≤ t := by
      simpa only [mem_Ioo, not_and_or, not_lt] using ht
    rcases h with h | h
    · have := neg_le_abs (t - T / 2)
      linarith
    · have := le_abs_self (t - T / 2)
      linarith


/-- A compact time cutoff and a common compact spatial support give compact
support on the product, using `IsCompact.prod` and `closure_minimal`. -/
theorem hasCompactSupport_time_cutoff {E : Type*} [TopologicalSpace E] [T2Space E]
    (χ : ℝ → ℝ) (g : ℝ × E → ℝ) (B : Set E)
    (hχ : HasCompactSupport χ) (hB : IsCompact B)
    (hg : ∀ t z, z ∉ B → g (t, z) = 0) :
    HasCompactSupport (fun p : ℝ × E => χ p.1 * g p) := by
  -- The ordinary support lies in the product of the two compact sets.
  have hsub : Function.support (fun p : ℝ × E => χ p.1 * g p) ⊆
      tsupport χ ×ˢ B := by
    intro p hp
    have hn : χ p.1 * g p ≠ 0 := hp
    have ht : χ p.1 ≠ 0 := by
      intro h
      apply hn
      rw [h, zero_mul]
    have hz : p.2 ∈ B := by
      by_contra h
      apply hn
      rw [hg p.1 p.2 h, mul_zero]
    exact ⟨subset_closure ht, hz⟩
  -- Close that support inside the compact product.
  apply (hχ.prod hB).of_isClosed_subset (isClosed_tsupport _)
  exact closure_minimal hsub ((isClosed_tsupport χ).prod hB.isClosed)


/-- Clamped reflection preserves joint continuity of a field, using
`Continuous.if_le` to join its three branches at the endpoints. -/
theorem continuous_clamped_reflection {E : Type*} [TopologicalSpace E]
    {T : ℝ} (hT : 0 ≤ T) (f : ℝ × E → ℝ) (hf : Continuous f) :
    Continuous (fun p : ℝ × E =>
      if p.1 ≤ 0 then 2 * f (0, p.2) - f (max 0 (min T (-p.1)), p.2)
      else if p.1 ≤ T then f (max 0 (min T p.1), p.2)
      else 2 * f (T, p.2) - f (max 0 (min T (2 * T - p.1)), p.2)) := by
  -- All three branches are continuous, since the reflection times are clamped.
  have hc (u : ℝ × E → ℝ) (hu : Continuous u) :
      Continuous (fun p => f (max 0 (min T (u p)), p.2)) :=
    hf.comp (((continuous_const.max (continuous_const.min hu)).prodMk continuous_snd))
  have hmid : Continuous (fun p : ℝ × E => f (max 0 (min T p.1), p.2)) :=
    hc Prod.fst continuous_fst
  have hright : Continuous (fun p : ℝ × E =>
      2 * f (T, p.2) - f (max 0 (min T (2 * T - p.1)), p.2)) :=
    (continuous_const.mul (hf.comp (continuous_const.prodMk continuous_snd))).sub
      (hc _ (continuous_const.sub continuous_fst))
  have hleft : Continuous (fun p : ℝ × E =>
      2 * f (0, p.2) - f (max 0 (min T (-p.1)), p.2)) :=
    (continuous_const.mul (hf.comp (continuous_const.prodMk continuous_snd))).sub
      (hc _ continuous_fst.neg)
  -- At T the middle and reflected branches have the same value.
  have hinner : Continuous (fun p : ℝ × E =>
      if p.1 ≤ T then f (max 0 (min T p.1), p.2)
      else 2 * f (T, p.2) - f (max 0 (min T (2 * T - p.1)), p.2)) := by
    apply hmid.if_le hright continuous_fst continuous_const
    intro p hp
    have hpt : p.1 = T := hp
    simp only [hpt, min_self, max_eq_right hT]
    have heq : 2 * T - T = T := by ring
    rw [heq, min_self, max_eq_right hT]
    ring
  -- At zero the left reflection and the middle branch also agree.
  apply hleft.if_le hinner continuous_fst continuous_const
  intro p hp
  have hp0 : p.1 = 0 := hp
  simp only [hp0, hT, ite_true, neg_zero, min_eq_right hT, max_self]
  ring


/-- Clamped reflection preserves an affine-line derivative of a spatial field,
using `HasDerivAt.const_mul` and `HasDerivAt.sub`. -/
theorem hasDerivAt_clamped_reflection_spatial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (v : E) (f D : ℝ × E → ℝ)
    (hD : ∀ t ∈ Icc 0 T, ∀ x q, HasDerivAt (fun s : ℝ => f (t, x + s • v))
      (D (t, x + q • v)) q) (t : ℝ) (x : E) (q : ℝ) :
    HasDerivAt (fun s : ℝ =>
      if t ≤ 0 then 2 * f (0, x + s • v) - f (max 0 (min T (-t)), x + s • v)
      else if t ≤ T then f (max 0 (min T t), x + s • v)
      else 2 * f (T, x + s • v) - f (max 0 (min T (2 * T - t)), x + s • v))
      (if t ≤ 0 then 2 * D (0, x + q • v) - D (max 0 (min T (-t)), x + q • v)
      else if t ≤ T then D (max 0 (min T t), x + q • v)
      else 2 * D (T, x + q • v) - D (max 0 (min T (2 * T - t)), x + q • v)) q := by
  -- Every clamped time lies in the original strip.
  have hclamp (s : ℝ) : max 0 (min T s) ∈ Icc (0 : ℝ) T :=
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have htop : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  -- Differentiate the matching linear combination on each time branch.
  by_cases ht0 : t ≤ 0
  · simp only [ht0, ite_true]
    exact ((hD 0 hzero x q).const_mul 2).sub (hD _ (hclamp (-t)) x q)
  · by_cases htT : t ≤ T
    · simp only [ht0, htT, ite_false, ite_true]
      exact hD _ (hclamp t) x q
    · simp only [ht0, htT, ite_false]
      exact ((hD T htop x q).const_mul 2).sub (hD _ (hclamp (2 * T - t)) x q)


/-- The reflected time-derivative field is jointly continuous, using
`Continuous.if_le` at the two endpoints. -/
theorem continuous_clamped_time_field {E : Type*} [TopologicalSpace E]
    {T : ℝ} (hT : 0 ≤ T) (a : ℝ × E → ℝ) (ha : Continuous a) :
    Continuous (fun p : ℝ × E =>
      if p.1 ≤ 0 then a (max 0 (min T (-p.1)), p.2)
      else if p.1 ≤ T then a (max 0 (min T p.1), p.2)
      else a (max 0 (min T (2 * T - p.1)), p.2)) := by
  -- Clamp each reflection time continuously into the original strip.
  have hc (u : ℝ × E → ℝ) (hu : Continuous u) :
      Continuous (fun p => a (max 0 (min T (u p)), p.2)) :=
    ha.comp ((continuous_const.max (continuous_const.min hu)).prodMk continuous_snd)
  have hmid := hc Prod.fst continuous_fst
  have hright := hc (fun p => 2 * T - p.1) (continuous_const.sub continuous_fst)
  have hleft := hc (fun p => -p.1) continuous_fst.neg
  -- Both formulas agree at T and at zero.
  have hinner : Continuous (fun p : ℝ × E =>
      if p.1 ≤ T then a (max 0 (min T p.1), p.2)
      else a (max 0 (min T (2 * T - p.1)), p.2)) := by
    apply hmid.if_le hright continuous_fst continuous_const
    intro p hp
    have hpT : p.1 = T := hp
    have heq : 2 * T - T = T := by ring
    simp only [hpT, heq]
  apply hleft.if_le hinner continuous_fst continuous_const
  intro p hp
  have hp0 : p.1 = 0 := hp
  simp only [hp0, hT, ite_true, neg_zero]


/-- The lower reflected branch has the original time derivative at the
reflected time, by `HasDerivWithinAt.hasDerivAt` and the chain rule. -/
theorem hasDerivAt_lower_reflection_interior {f a : ℝ → ℝ} {T t : ℝ}
    (ht : t ∈ Ioo (-T) 0)
    (hf : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (a s) (Icc 0 T) s) :
    HasDerivAt (fun s => 2 * f 0 - f (-s)) (a (-t)) t := by
  -- The reflected time lies strictly inside the original strip.
  have hs : -t ∈ Ioo (0 : ℝ) T := by
    constructor <;> linarith [ht.1, ht.2]
  have hd : HasDerivAt f (a (-t)) (-t) :=
    (hf (-t) ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  -- Reflection contributes one minus sign, and subtraction contributes another.
  have hc := (hd.comp t (hasDerivAt_id t).neg).const_sub (2 * f 0)
  simpa only [Function.comp_def, Pi.neg_apply, mul_neg, mul_one, neg_neg] using hc

/-- The upper reflected branch has the original time derivative at the
reflected time, by `HasDerivWithinAt.hasDerivAt` and the chain rule. -/
theorem hasDerivAt_upper_reflection_interior {f a : ℝ → ℝ} {T t : ℝ}
    (ht : t ∈ Ioo T (2 * T))
    (hf : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (a s) (Icc 0 T) s) :
    HasDerivAt (fun s => 2 * f T - f (2 * T - s)) (a (2 * T - t)) t := by
  -- The reflected time lies strictly inside the original strip.
  have hs : 2 * T - t ∈ Ioo (0 : ℝ) T := by
    constructor <;> linarith [ht.1, ht.2]
  have hd : HasDerivAt f (a (2 * T - t)) (2 * T - t) :=
    (hf _ ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  -- The signs from reflection and subtraction cancel.
  have hc := (hd.comp t ((hasDerivAt_id t).const_sub (2 * T))).const_sub (2 * f T)
  simpa only [Function.comp_def, id_eq, mul_neg, mul_one, neg_neg] using hc

open Filter in
private theorem hasDerivAt_clamped_reflection_time {T : ℝ} (hT : 0 < T)
    {f a : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (a t) (Icc 0 T) t)
    (t : ℝ) (ht : t ∈ Ioo (-T) (2 * T)) :
    HasDerivAt (fun s =>
      if s ≤ 0 then 2 * f 0 - f (max 0 (min T (-s)))
      else if s ≤ T then f (max 0 (min T s))
      else 2 * f T - f (max 0 (min T (2 * T - s))))
      (if t ≤ 0 then a (max 0 (min T (-t)))
      else if t ≤ T then a (max 0 (min T t))
      else a (max 0 (min T (2 * T - t)))) t := by
  -- On each open branch the corresponding time already belongs to the strip.
  have clamp (s : ℝ) (hs : s ∈ Icc 0 T) : max 0 (min T s) = s :=
    (congrArg (max 0) (min_eq_right hs.2)).trans (max_eq_right hs.1)
  have lower (s : ℝ) (hs : s ∈ Ioo (-T) 0) : -s ∈ Icc 0 T :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have upper (s : ℝ) (hs : s ∈ Ioo T (2 * T)) : 2 * T - s ∈ Icc 0 T :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  by_cases ht0 : t < 0
  · simp only [ht0.le, ite_true, clamp _ (lower t ⟨ht.1, ht0⟩)]
    apply (hasDerivAt_lower_reflection_interior ⟨ht.1, ht0⟩ hf).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht0] with s hs
    simp only [hs.2.le, ite_true, clamp _ (lower s hs)]
  by_cases htT : T < t
  · have hn : ¬t ≤ 0 := not_le.mpr (hT.trans htT)
    simp only [hn, htT.not_ge, ite_false, clamp _ (upper t ⟨htT, ht.2⟩)]
    apply (hasDerivAt_upper_reflection_interior ⟨htT, ht.2⟩ hf).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds htT ht.2] with s hs
    simp only [not_le.mpr (hT.trans hs.1), hs.1.not_ge, ite_false, clamp _ (upper s hs)]
  -- At zero, restrict the right derivative only by the locally irrelevant upper bound.
  rcases (le_of_not_gt ht0).eq_or_lt with hz | hp
  · subst t
    have hright : HasDerivWithinAt f (a 0) (Ici 0) 0 := by
      apply (hasDerivWithinAt_inter (Iic_mem_nhds hT)).mp
      exact hf 0 ⟨le_rfl, hT.le⟩
    simp only [le_refl, ite_true, neg_zero, clamp _ (show (0 : ℝ) ∈ Icc 0 T from
      ⟨le_rfl, hT.le⟩)]
    apply (hasDerivAt_reflect_zero hright).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hT) hT] with s hs
    rcases lt_trichotomy s 0 with hs0 | rfl | hs0
    · simp only [hs0, hs0.le, ite_true, clamp _ (lower s ⟨hs.1, hs0⟩)]
    · simp only [le_refl, ite_true, lt_irrefl, ite_false, neg_zero,
        clamp _ (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)]
      ring
    · simp only [hs0.not_ge, hs.2.le, hs0.not_gt, ite_false, ite_true,
        clamp _ ⟨hs0.le, hs.2.le⟩]
  -- At T, restrict the left derivative only by the locally irrelevant lower bound.
  rcases (le_of_not_gt htT).eq_or_lt with htop | hmid
  · subst t
    have hleft : HasDerivWithinAt f (a T) (Iic T) T := by
      apply (hasDerivWithinAt_inter (Ici_mem_nhds hT)).mp
      rw [inter_comm]
      exact hf T ⟨hT.le, le_rfl⟩
    simp only [hT.not_ge, le_refl, ite_false, ite_true, clamp _ ⟨hT.le, le_rfl⟩]
    apply (hasDerivAt_reflect_upper hleft).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hT (show T < 2 * T by linarith)] with s hs
    by_cases hsT : T < s
    · simp only [hs.1.not_ge, hsT.not_ge, hsT, ite_false, ite_true,
        clamp _ (upper s ⟨hsT, hs.2⟩)]
    · simp only [hs.1.not_ge, hsT, le_of_not_gt hsT, ite_false, ite_true,
        clamp _ ⟨hs.1.le, le_of_not_gt hsT⟩]
  -- Strictly inside the strip the within derivative is an ordinary derivative.
  simp only [hp.not_ge, hmid.le, ite_false, ite_true, clamp _ ⟨hp.le, hmid.le⟩]
  apply ((hf t ⟨hp.le, hmid.le⟩).hasDerivAt (Icc_mem_nhds hp hmid)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hp hmid] with s hs
  simp only [hs.1.not_ge, hs.2.le, ite_false, ite_true, clamp _ ⟨hs.1.le, hs.2.le⟩]

open Filter in
/-- The closed-strip test extends to the global affine-line test interface of
`exists_toda_row_link_two_c12_moving_forward_identities`, with two-sided time
derivatives, joint continuity, and compact support. -/
theorem exists_closed_strip_c12_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (v : ι → E) {T : ℝ} (hT : 0 < T)
    (f a : ℝ × E → ℝ) (D : ι → ℝ × E → ℝ) (DD : ι → ι → ℝ × E → ℝ)
    (B : Set E) (hB : IsCompact B)
    (hf : ContinuousOn f (Icc 0 T ×ˢ (univ : Set E)))
    (ha : ContinuousOn a (Icc 0 T ×ˢ (univ : Set E)))
    (hD : ∀ i, ContinuousOn (D i) (Icc 0 T ×ˢ (univ : Set E)))
    (hDD : ∀ i j, ContinuousOn (DD i j) (Icc 0 T ×ˢ (univ : Set E)))
    (hBzero : ∀ t ∈ Icc 0 T, ∀ z, z ∉ B →
      f (t, z) = 0 ∧ a (t, z) = 0 ∧ (∀ i, D i (t, z) = 0) ∧
      (∀ i j, DD i j (t, z) = 0))
    (ht : ∀ t ∈ Icc 0 T, ∀ z, HasDerivWithinAt (fun s => f (s, z))
      (a (t, z)) (Icc 0 T) t)
    (hd : ∀ i t, t ∈ Icc 0 T → ∀ z q,
      HasDerivAt (fun s : ℝ => f (t, z + s • v i)) (D i (t, z + q • v i)) q)
    (hdd : ∀ i j t, t ∈ Icc 0 T → ∀ z q,
      HasDerivAt (fun s : ℝ => D i (t, z + s • v j)) (DD i j (t, z + q • v j)) q) :
    ∃ (F A : ℝ × E → ℝ) (G : ι → ℝ × E → ℝ) (GG : ι → ι → ℝ × E → ℝ),
      Continuous F ∧ HasCompactSupport F ∧ Continuous A ∧
      (∀ i, Continuous (G i)) ∧ (∀ i j, Continuous (GG i j)) ∧
      (∀ t z, HasDerivAt (fun s => F (s, z)) (A (t, z)) t) ∧
      (∀ i t z q, HasDerivAt (fun s : ℝ => F (t, z + s • v i))
        (G i (t, z + q • v i)) q) ∧
      (∀ i j t z q, HasDerivAt (fun s : ℝ => G i (t, z + s • v j))
        (GG i j (t, z + q • v j)) q) ∧
      (∀ t ∈ Icc 0 T, ∀ z, F (t, z) = f (t, z) ∧ A (t, z) = a (t, z) ∧
        (∀ i, G i (t, z) = D i (t, z)) ∧ (∀ i j, GG i j (t, z) = DD i j (t, z))) := by
  -- Reflect the value and spatial fields linearly and the time field evenly.
  let c (s : ℝ) := max 0 (min T s)
  let R (g : ℝ × E → ℝ) (p : ℝ × E) :=
    if p.1 ≤ 0 then 2 * g (0, p.2) - g (c (-p.1), p.2)
    else if p.1 ≤ T then g (c p.1, p.2)
    else 2 * g (T, p.2) - g (c (2 * T - p.1), p.2)
  let Ra (p : ℝ × E) :=
    if p.1 ≤ 0 then a (c (-p.1), p.2)
    else if p.1 ≤ T then a (c p.1, p.2)
    else a (c (2 * T - p.1), p.2)
  have hc (s : ℝ) : c s ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hc_eq (s : ℝ) (hs : s ∈ Icc 0 T) : c s = s := by
    dsimp only [c]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have htop : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  -- Precomposing with the clamp lets the continuity lemmas use only strip data.
  let C (p : ℝ × E) : ℝ × E := (c p.1, p.2)
  have hC (g : ℝ × E → ℝ) (hg : ContinuousOn g (Icc 0 T ×ˢ (univ : Set E))) :
      Continuous (g ∘ C) :=
    hg.comp_continuous
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
      (fun p => ⟨hc p.1, mem_univ _⟩)
  have hR (g : ℝ × E → ℝ) (hg : ContinuousOn g (Icc 0 T ×ˢ (univ : Set E))) :
      Continuous (R g) := by
    have h := continuous_clamped_reflection hT.le (g ∘ C) (hC g hg)
    change Continuous (R (g ∘ C)) at h
    simpa only [R, Function.comp_apply, C, hc_eq _ h0, hc_eq _ htop,
      hc_eq _ (hc _)] using h
  have hRa : Continuous Ra := by
    have h := continuous_clamped_time_field hT.le (a ∘ C) (hC a ha)
    change Continuous (fun p : ℝ × E =>
      if p.1 ≤ 0 then (a ∘ C) (c (-p.1), p.2)
      else if p.1 ≤ T then (a ∘ C) (c p.1, p.2)
      else (a ∘ C) (c (2 * T - p.1), p.2)) at h
    simpa only [Function.comp_apply, C, hc_eq _ (hc _)] using h
  -- Multiply by the cutoff and use its product-rule time field.
  obtain ⟨χ, hχ, hχc, hχone, hχzero⟩ := exists_reflection_time_cutoff hT
  have hχderiv (t : ℝ) : HasDerivAt χ (deriv χ t) t :=
    (hχ.differentiable (by simp) t).hasDerivAt
  let cut (g : ℝ × E → ℝ) (p : ℝ × E) := χ p.1 * g p
  let A (p : ℝ × E) := deriv χ p.1 * R f p + χ p.1 * Ra p
  have hcut (g : ℝ × E → ℝ) (hg : Continuous g) : Continuous (cut g) :=
    (hχ.continuous.comp continuous_fst).mul hg
  refine ⟨cut (R f), A, fun i => cut (R (D i)), fun i j => cut (R (DD i j)),
    hcut _ (hR f hf), ?_, ?_, fun i => hcut _ (hR _ (hD i)),
    fun i j => hcut _ (hR _ (hDD i j)), ?_, ?_, ?_, ?_⟩
  · -- All sampled times are in the strip, so reflection keeps the spatial support.
    apply hasCompactSupport_time_cutoff χ (R f) B hχc hB
    intro t z hz
    have hz' (s : ℝ) (hs : s ∈ Icc 0 T) := (hBzero s hs z hz).1
    simp only [R, hz' _ h0, hz' _ htop, hz' _ (hc _), mul_zero, sub_zero, ite_self]
  · exact (((hχ.continuous_deriv (by simp)).comp continuous_fst).mul (hR f hf)).add
      (hcut Ra hRa)
  · intro t z
    by_cases hi : t ∈ Ioo (-T) (2 * T)
    · -- Inside the reflected interval, including both joins, apply the product rule.
      exact (hχderiv t).mul (hasDerivAt_clamped_reflection_time hT
        (fun s hs => ht s hs z) t hi)
    · -- In the exterior the cutoff and its derivative vanish, including at its edges.
      have hz := hχzero t hi
      have hz' : deriv χ t = 0 := by
        rcases le_or_gt t (-T) with hlo | hlo
        · apply HasDerivWithinAt.deriv_eq_zero _ (uniqueDiffWithinAt_Iic t)
          apply (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr_of_mem _ le_rfl
          exact fun s hs => hχzero s (fun h => (not_lt.mpr (hs.trans hlo)) h.1)
        · have hup : 2 * T ≤ t := le_of_not_gt (fun h => hi ⟨hlo, h⟩)
          apply HasDerivWithinAt.deriv_eq_zero _ (uniqueDiffWithinAt_Ici t)
          apply (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr_of_mem _ le_rfl
          exact fun s hs => hχzero s (fun h => (not_lt.mpr (hup.trans hs)) h.2)
      -- The difference quotient factors into the cutoff slope and a continuous factor.
      change HasDerivAt (fun s => χ s * R f (s, z))
        (deriv χ t * R f (t, z) + χ t * Ra (t, z)) t
      rw [hz, hz', zero_mul, zero_mul, add_zero, hasDerivAt_iff_tendsto_slope]
      have hχs := (hχderiv t).tendsto_slope
      rw [hz'] at hχs
      have hRs : Continuous (fun s : ℝ => R f (s, z)) :=
        (hR f hf).comp (continuous_id.prodMk continuous_const)
      have hprod := hχs.mul (hRs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      simpa only [slope_fun_def_field, hz, zero_mul, sub_zero, mul_div_right_comm] using hprod
  · -- The time cutoff is constant along every first spatial line.
    intro i t z q
    exact (hasDerivAt_clamped_reflection_spatial hT.le (v i) f (D i) (hd i) t z q).const_mul
      (χ t)
  · -- The same line rule applies to each first derivative field.
    intro i j t z q
    exact (hasDerivAt_clamped_reflection_spatial hT.le (v j) (D i) (DD i j)
      (hdd i j) t z q).const_mul (χ t)
  · intro t hs z
    -- The cutoff has zero derivative on the whole closed strip by one-sided uniqueness.
    have hχflat : deriv χ t = 0 := by
      apply HasDerivWithinAt.deriv_eq_zero _ (uniqueDiffOn_Icc hT t hs)
      apply (hasDerivWithinAt_const t (Icc 0 T) (1 : ℝ)).congr_of_mem hχone hs
    have hmatch (g : ℝ × E → ℝ) : R g (t, z) = g (t, z) := by
      rcases hs.1.eq_or_lt with heq | hpos
      · subst t
        simp only [R, le_refl, ite_true, neg_zero, hc_eq _ h0]
        ring
      · simp only [R, hpos.not_ge, hs.2, ite_false, ite_true, hc_eq _ hs]
    have hamatch : Ra (t, z) = a (t, z) := by
      rcases hs.1.eq_or_lt with heq | hpos
      · subst t
        simp only [Ra, le_refl, ite_true, neg_zero, hc_eq _ h0]
      · simp only [Ra, hpos.not_ge, hs.2, ite_false, ite_true, hc_eq _ hs]
    simp only [cut, hχone t hs, one_mul, A, hχflat, zero_mul, zero_add,
      hmatch, hamatch, implies_true, and_self]

end PathLaws.Polymer.OCY
