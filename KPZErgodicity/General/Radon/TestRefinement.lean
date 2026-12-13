module

public import GreensCDRP.Frozen.Assumptions.ICMTestFamily
public import GreensCDRP.Topology.Provider.ICMTestFamilyExists
public import KPZErgodicity.Frozen.AppendixD.FullSupportTopology
public import KPZErgodicity.Frozen.AppendixD.QuotientTestFamily
public import GreensCDRP.MeasureTheory.GaussianWeight
public import Mathlib

/-!
Compact tests for `sec:quotient`: canonical Radon objects, fixed-window witnesses,
LF density and compact-mass cutoffs.
-/

@[expose] public section

namespace KPZErgodicity.Measure

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- Positive Borel measures finite on compact sets, including zero, in `sec:quotient`. -/
abbrev PositiveRadonMeasure := AppendixD.PositiveRadonMeasure

/-- Radon measures with support equal to the real line, in `sec:quotient`. -/
abbrev FullSupportMeasure := AppendixD.FullSupportMeasure

/-- Certified compact-test integration from `sec:quotient`. -/
noncomputable abbrev testIntegral (μ : PositiveRadonMeasure) (ψ : C_c(ℝ, ℝ)) :=
  AppendixD.testIntegral μ ψ

/-- The initial topology of compact-test integrals, in `sec:quotient`. -/
noncomputable abbrev vagueTopology : TopologicalSpace PositiveRadonMeasure :=
  AppendixD.vagueTopology

/-- The vague subspace topology on full-support measures, in `lem:subspace`. -/
noncomputable abbrev fullSupportTopology : TopologicalSpace FullSupportMeasure :=
  AppendixD.fullSupportTopology

/-- LF density among nonnegative compact tests, in `sec:quotient`. -/
abbrev IsDenseInNonnegativeCompactlySupported (φ : ℕ → C_c(ℝ, ℝ)) : Prop :=
  AppendixD.is_dense_in_compactly_supported φ

/-- Nonnegative nonzero LF-dense tests with interval witnesses, in `sec:quotient`. -/
abbrev IsQuotientTestFamily (φ : ℕ → C_c(ℝ, ℝ)) : Prop :=
  AppendixD.is_quotient_test_family φ

/-- An admissible test sequence for the quotient construction in `sec:quotient`. -/
abbrev QuotientTestFamily := AppendixD.QuotientTestFamily

/-- Fixed-window uniform approximation implies the LF density used in
`sec:quotient`; arbitrary admissible families need only the latter property. -/
theorem lf_dense_of_fixed_window
    (φ : ℕ → C_c(ℝ, ℝ)) (hφ : GreensCDRP.IsICMTestFamily (fun j => φ j)) :
    IsDenseInNonnegativeCompactlySupported φ := by
  intro ψ hψ ε hε p hp
  -- Fix a window containing the target and its seminorm bound.
  obtain ⟨k, hk, hs⟩ := GreensCDRP.exists_nat_tsupport_subset_Icc ψ.hasCompactSupport
  obtain ⟨C, hC, hbound⟩ := hp k hk
  have hCp : 0 < C + 1 := by linarith
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε hCp
  -- Approximate in the same window with a sufficiently small uniform error.
  obtain ⟨j, hjs, hj⟩ := hφ.2 k hk ψ ψ.continuous hψ hs δ hδ
  have hsub : tsupport (φ j - ψ) ⊆ Set.Icc (-(k : ℝ)) k := by
    exact (tsupport_sub _ _).trans (Set.union_subset hjs hs)
  have hnorm : ‖(φ j - ψ).toBoundedContinuousFunction‖ ≤ δ := by
    apply (BoundedContinuousFunction.norm_le hδ.le).2
    intro x
    exact (hj x).le
  -- The seminorm estimate converts uniform approximation into LF approximation.
  refine ⟨j, (hbound _ hsub).trans_lt ?_⟩
  have hmul : C * δ < ε := by
    have heq : δ * (C + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hCp)
    nlinarith
  exact (mul_le_mul_of_nonneg_left hnorm hC).trans_lt hmul

private theorem tent_support (a b : ℝ) :
    tsupport (fun x : ℝ => max 0 (min (x - a) (b - x))) ⊆ Set.Icc a b := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hp : 0 < min (x - a) (b - x) := by
    by_contra h
    exact hx (by simp [max_eq_left (le_of_not_gt h)])
  exact ⟨by linarith [(lt_min_iff.mp hp).1], by linarith [(lt_min_iff.mp hp).2]⟩

private noncomputable def tent (a b : ℝ) : C_c(ℝ, ℝ) :=
  ⟨⟨fun x => max 0 (min (x - a) (b - x)),
    continuous_const.max ((continuous_id.sub continuous_const).min
      (continuous_const.sub continuous_id))⟩,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tent_support a b)⟩

private theorem tent_ne_zero {a b : ℝ} (hab : a < b) : tent a b ≠ 0 := by
  intro h
  have hval := congrArg (fun f : C_c(ℝ, ℝ) => f ((a + b) / 2)) h
  have hp : 0 < min ((a + b) / 2 - a) (b - (a + b) / 2) := lt_min (by linarith) (by linarith)
  change max 0 (min ((a + b) / 2 - a) (b - (a + b) / 2)) = 0 at hval
  linarith [le_max_right 0 (min ((a + b) / 2 - a) (b - (a + b) / 2))]

/-- Nonzero fixed-window tests together with rational tents, for `sec:quotient`. -/
theorem exists_strong_test_family :
    ∃ φ : ℕ → C_c(ℝ, ℝ),
      GreensCDRP.IsICMTestFamily (fun j => φ j) ∧
      (∀ j, φ j ≠ 0) ∧
      (∀ a b : ℝ, a < b → ∃ j, tsupport (φ j) ⊆ Set.Ioo a b) := by
  classical
  obtain ⟨u, hu⟩ := GreensCDRP.Provider.exists_icm_test_family
  let v : ℕ → C_c(ℝ, ℝ) := fun j => ⟨⟨u j, (hu.1 j).1⟩, (hu.1 j).2.2⟩
  let w : ℕ → C_c(ℝ, ℝ) := fun j => if v j = 0 then tent (-1) 1 else v j
  have hwn : ∀ j, w j ≠ 0 := by
    intro j
    dsimp [w]
    split_ifs with h
    · exact tent_ne_zero (by norm_num)
    · exact h
  have hwp : ∀ j x, 0 ≤ w j x := by
    intro j x
    dsimp [w]
    split_ifs
    · exact le_max_left _ _
    · exact (hu.1 j).2.1 x
  -- A nonzero target forces the original approximant to survive zero removal.
  have hnonzero : ∀ (f : ℝ → ℝ), Continuous f → (∀ x, 0 ≤ f x) →
      (∃ x, 0 < f x) → ∀ k : ℕ, 1 ≤ k → tsupport f ⊆ Set.Icc (-(k : ℝ)) k →
      ∀ ε : ℝ, 0 < ε → ∃ j, tsupport (w j) ⊆ Set.Icc (-(k : ℝ)) k ∧
        ∀ x, |w j x - f x| < ε := by
    intro f hf hfp ⟨x, hx⟩ k hk hs ε hε
    obtain ⟨j, hjs, hj⟩ := hu.2 k hk f hf hfp hs (min ε (f x / 2))
      (lt_min hε (by linarith))
    have hv : v j ≠ 0 := by
      intro hv
      have hz : u j x = 0 := congrArg (fun g : C_c(ℝ, ℝ) => g x) hv
      have h := hj x
      rw [hz, zero_sub, abs_neg, abs_of_pos hx] at h
      exact (not_lt_of_ge ((min_le_right ε (f x / 2)).trans (by linarith))) h
    refine ⟨j, ?_, ?_⟩
    · dsimp only [w]
      rw [ite_eq_right hv]
      exact hjs
    · intro y
      dsimp only [w]
      rw [ite_eq_right hv]
      exact (hj y).trans_le (min_le_left _ _)
  -- The zero target is approximated through a small positive tent in the same window.
  have hw : GreensCDRP.IsICMTestFamily (fun j => w j) := by
    refine ⟨fun j => ⟨(w j).continuous, hwp j, (w j).hasCompactSupport⟩, ?_⟩
    intro k hk f hf hfp hs ε hε
    by_cases hz : ∀ x, f x = 0
    · let g : ℝ → ℝ := fun x => (ε / 4) * tent (-1) 1 x
      have hgs : tsupport g ⊆ Set.Icc (-(k : ℝ)) k := by
        refine (tsupport_mul_subset_right (f := fun _ : ℝ => ε / 4) (g := fun x => tent (-1) 1 x)).trans ((tent_support (-1) 1).trans ?_)
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        intro x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      obtain ⟨j, hjs, hj⟩ := hnonzero g (continuous_const.mul (tent (-1) 1).continuous)
        (fun x => mul_nonneg (by positivity) (le_max_left _ _))
        ⟨0, by dsimp [g, tent]; norm_num; positivity⟩ k hk hgs (ε / 2) (by positivity)
      refine ⟨j, hjs, fun x => ?_⟩
      have ht : tent (-1) 1 x ≤ 1 := by
        change max 0 (min (x - -1) (1 - x)) ≤ 1
        apply max_le (by norm_num)
        have h1 := min_le_left (x - -1) (1 - x)
        have h2 := min_le_right (x - -1) (1 - x)
        linarith
      have hg : |g x| ≤ ε / 4 := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (le_max_left _ _))]
        exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (mul_one _)
      rw [hz x, sub_zero]
      have htri := abs_add_le (w j x - g x) (g x)
      have heq : w j x - g x + g x = w j x := by ring
      rw [heq] at htri
      linarith [hj x]
    · have hp : ∃ x, 0 < f x := by
        push Not at hz
        obtain ⟨x, hx⟩ := hz
        exact ⟨x, lt_of_le_of_ne (hfp x) (Ne.symm hx)⟩
      exact hnonzero f hf hfp hp k hk hs ε hε
  -- Append the rational tents without removing any of the fixed-window approximants.
  let Q := {p : ℚ × ℚ // p.1 < p.2}
  have : Nonempty Q := ⟨⟨(0, 1), by norm_num⟩⟩
  obtain ⟨q, hq⟩ := exists_surjective_nat Q
  let φ : ℕ → C_c(ℝ, ℝ) := fun j =>
    if j % 2 = 0 then w (j / 2) else tent (q (j / 2)).1.1 (q (j / 2)).1.2
  have heven : ∀ j, φ (2 * j) = w j := by intro j; simp [φ]
  have hodd : ∀ j, φ (2 * j + 1) = tent (q j).1.1 (q j).1.2 := by intro j; simp [φ, Nat.add_div]
  refine ⟨φ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j
    refine ⟨(φ j).continuous, ?_, (φ j).hasCompactSupport⟩
    intro x
    dsimp [φ]
    split_ifs
    · exact hwp _ _
    · exact le_max_left _ _
  · intro k hk f hf hfp hs ε hε
    obtain ⟨j, hjs, hj⟩ := hw.2 k hk f hf hfp hs ε hε
    exact ⟨2 * j, by simpa only [heven] using hjs, by simpa only [heven] using hj⟩
  · intro j
    dsimp [φ]
    split_ifs
    · exact hwn _
    · exact tent_ne_zero (by exact_mod_cast (q (j / 2)).2)
  · intro a b hab
    obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
    obtain ⟨s, hrs, hsb⟩ := exists_rat_btwn hrb
    have hrs' : r < s := by exact_mod_cast hrs
    obtain ⟨j, hj⟩ := hq ⟨(r, s), hrs'⟩
    refine ⟨2 * j + 1, ?_⟩
    rw [hodd, hj]
    exact (tent_support r s).trans (fun x hx => ⟨har.trans_le hx.1, hx.2.trans_lt hsb⟩)

private def boundedTestMap : C_c(ℝ, ℝ) →ₗ[ℝ] (BoundedContinuousFunction ℝ ℝ) where
  toFun := CompactlySupportedContinuousMap.toBoundedContinuousFunction
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

/-- Uniform approximation by an admissible family, as used for the cutoff in `sec:quotient`. -/
theorem QuotientTestFamily.exists_uniform_approx (φ : QuotientTestFamily)
    (ψ : C_c(ℝ, ℝ)) (hψ : ∀ x, 0 ≤ ψ x) (ε : ℝ) (hε : 0 < ε) :
    ∃ j, ∀ x, |φ.1 j x - ψ x| < ε := by
  let p := (normSeminorm ℝ (BoundedContinuousFunction ℝ ℝ)).comp boundedTestMap
  obtain ⟨j, hj⟩ := φ.2.2.1 ψ hψ ε hε p (by
    intro k hk
    exact ⟨1, zero_le_one, fun g _ => by simp [p, boundedTestMap]⟩)
  refine ⟨j, fun x => lt_of_le_of_lt ?_ hj⟩
  exact BoundedContinuousFunction.norm_coe_le_norm (boundedTestMap (φ.1 j - ψ)) x

/-- A single test controls compact mass, the cutoff step of `sec:quotient`. -/
theorem compact_mass_cutoff (φ : QuotientTestFamily) (k : ℕ) (hk : 1 ≤ k) :
    ∃ j, ∀ ν : PositiveRadonMeasure,
      ν.1.real (Set.Icc (-(k : ℝ)) k) ≤ 2 * (testIntegral ν (φ.1 j)).1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- Construct the compact cutoff that equals one on the given window.
  let χ : ℝ → ℝ := fun x => min 1 (max 0 ((k : ℝ) + 1 - |x|))
  have hχc : Continuous χ := continuous_const.min
    (continuous_const.max (continuous_const.sub continuous_abs))
  have hχs : tsupport χ ⊆ Set.Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have hx' : χ x ≠ 0 := hx
    have hpos : 0 < (k : ℝ) + 1 - |x| := by
      by_contra h
      have : χ x = 0 := by simp [χ, max_eq_left (le_of_not_gt h)]
      exact hx' this
    rw [Set.mem_Icc]
    constructor <;> linarith [le_abs_self x, neg_le_abs x]
  let ψ : C_c(ℝ, ℝ) := ⟨⟨χ, hχc⟩,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hχs⟩
  -- Approximate the cutoff within one half, uniformly on the whole line.
  obtain ⟨j, hj⟩ := φ.exists_uniform_approx ψ
    (fun x => le_min zero_le_one (le_max_left _ _)) (1 / 2) (by norm_num)
  refine ⟨j, fun ν => ?_⟩
  have : IsFiniteMeasureOnCompacts ν.1 := ν.2
  have hi : Integrable (fun x : ℝ => (Set.Icc (-(k : ℝ)) k).indicator (fun _ => (1 : ℝ)) x) ν.1 :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hbound : ∀ x, (Set.Icc (-(k : ℝ)) k).indicator (fun _ => (1 : ℝ)) x ≤ 2 * φ.1 j x := by
    intro x
    by_cases hx : x ∈ Set.Icc (-(k : ℝ)) k
    · rw [Set.indicator_of_mem hx]
      have habs : |x| ≤ (k : ℝ) := abs_le.mpr hx
      have hone : ψ x = 1 := by
        change min 1 (max 0 ((k : ℝ) + 1 - |x|)) = 1
        apply min_eq_left
        exact (by linarith only [habs, hk'] : (1 : ℝ) ≤ (k : ℝ) + 1 - |x|).trans (le_max_right _ _)
      have h := hj x
      rw [hone, abs_lt] at h
      linarith
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (by norm_num) (φ.2.1 j x)
  -- Integrate the pointwise domination of the window indicator.
  have h := integral_mono hi ((testIntegral ν (φ.1 j)).2.1.const_mul 2) hbound
  change (∫ x, (Set.Icc (-(k : ℝ)) k).indicator (1 : ℝ → ℝ) x ∂ν.1) ≤ _ at h
  simpa only [integral_indicator_one measurableSet_Icc, integral_const_mul,
    (testIntegral ν (φ.1 j)).2.2] using h

end KPZErgodicity.Measure
