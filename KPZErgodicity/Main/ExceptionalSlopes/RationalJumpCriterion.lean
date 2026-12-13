module

public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalUnitEdgeSlopes
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.RationalBusemannJumpTest

@[expose] public section

open Filter
open scoped Topology

namespace KPZErgodicity

-- Cross-order and same-slope order compare brackets even at coincident endpoints.
private theorem unitEdge_increment_le (b : SignedCocycle)
    (horder : ∀ a c : ℝ, a < c →
      b a .plus ((0,0),(0,1)) ≤ b c .minus ((0,0),(0,1)))
    (hsigned : ∀ a : ℝ,
      b a .minus ((0,0),(0,1)) ≤ b a .plus ((0,0),(0,1)))
    (L p q R : ℝ) (hLp : L ≤ p) (hqR : q ≤ R) :
    b q .minus ((0,0),(0,1)) - b p .plus ((0,0),(0,1)) ≤
      b R .minus ((0,0),(0,1)) - b L .plus ((0,0),(0,1)) := by
  -- At equality use signed order; otherwise use cross-order.
  have hl : b L .plus ((0,0),(0,1)) ≤ b p .plus ((0,0),(0,1)) := by
    rcases hLp.eq_or_lt with h | h
    · subst p; exact le_rfl
    · exact le_trans (horder L p h) (hsigned p)
  have hr : b q .minus ((0,0),(0,1)) ≤ b R .minus ((0,0),(0,1)) := by
    rcases hqR.eq_or_lt with h | h
    · subst R; exact le_rfl
    · exact le_trans (hsigned q) (horder q R h)
  exact sub_le_sub hr hl


-- A jump gives rational brackets at every positive scale.
private theorem unitEdge_hit_implies_test (b : SignedCocycle) (kappa mu a : ℝ)
    (ha : a ∈ Set.Icc kappa mu)
    (hjump : b a .minus ((0,0),(0,1)) < b a .plus ((0,0),(0,1)))
    (hleft : Tendsto (fun c : ℝ => b c .plus ((0,0),(0,1))) (𝓝[<] a)
      (𝓝 (b a .minus ((0,0),(0,1)))))
    (hright : Tendsto (fun c : ℝ => b c .minus ((0,0),(0,1))) (𝓝[>] a)
      (𝓝 (b a .plus ((0,0),(0,1))))) :
    rational_busemann_jump_test b kappa mu := by
  -- Choose a reciprocal strictly below half the size of the jump.
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 <
    (b a .plus ((0,0),(0,1)) - b a .minus ((0,0),(0,1))) / 2 by linarith)
  let ell : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hell : 1 / (ell : ℝ) <
      (b a .plus ((0,0),(0,1)) - b a .minus ((0,0),(0,1))) / 2 := by
    simpa [ell] using hn
  let δ : ℝ := (b a .plus ((0,0),(0,1)) - b a .minus ((0,0),(0,1)) -
    1 / (ell : ℝ)) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  -- One-sided convergence supplies neighborhoods in which the values are close to the limits.
  have hlev : ∀ᶠ c in 𝓝[<] a,
      b c .plus ((0,0),(0,1)) < b a .minus ((0,0),(0,1)) + δ :=
    (tendsto_order.mp hleft).2 _ (by linarith)
  have hrev : ∀ᶠ c in 𝓝[>] a,
      b a .plus ((0,0),(0,1)) - δ < b c .minus ((0,0),(0,1)) :=
    (tendsto_order.mp hright).1 _ (by linarith)
  obtain ⟨l, u, ⟨hla, hau⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (eventually_nhdsWithin_iff.mp hlev)
  obtain ⟨l', u', ⟨hl'a, hau'⟩, hl'u'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (eventually_nhdsWithin_iff.mp hrev)
  refine ⟨ell, ?_⟩
  intro m
  have hm : 0 < (1 / (m : ℝ)) := by positivity
  -- Rational density gives strict brackets inside both neighborhoods and the scale window.
  obtain ⟨p, hp₁, hp₂⟩ := exists_rat_btwn
    (show max l (a - 1 / (m : ℝ) / 2) < a by
      exact max_lt hla (by linarith))
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn
    (show a < min u' (a + 1 / (m : ℝ) / 2) by
      exact lt_min hau' (by linarith))
  have hpbound := hlu ⟨lt_of_le_of_lt (le_max_left _ _) hp₁, lt_trans hp₂ hau⟩ hp₂
  have hqbound := hl'u' ⟨lt_trans hl'a hq₁, lt_of_lt_of_le hq₂ (min_le_left _ _)⟩ hq₁
  have hpwindow : a - 1 / (m : ℝ) / 2 < (p : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hp₁
  have hqwindow : (q : ℝ) < a + 1 / (m : ℝ) / 2 :=
    lt_of_lt_of_le hq₂ (min_le_right _ _)
  refine ⟨p, q, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [ha.1]
  · exact_mod_cast lt_trans hp₂ hq₁
  · linarith [ha.2]
  · linarith
  · dsimp [δ] at hpbound hqbound
    linarith

-- Shrinking rational brackets have a common limit in the prescribed interval.
private theorem unitEdge_bracket_limit (b : SignedCocycle) (kappa mu : ℝ)
    (horder : ∀ a c : ℝ, a < c →
      b a .plus ((0,0),(0,1)) ≤ b c .minus ((0,0),(0,1)))
    (hsigned : ∀ a : ℝ,
      b a .minus ((0,0),(0,1)) ≤ b a .plus ((0,0),(0,1)))
    (htest : rational_busemann_jump_test b kappa mu) :
    ∃ ell : ℕ+, ∃ a ∈ Set.Icc kappa mu, ∀ L R : ℝ, L < a → a < R →
      1 / (ell : ℝ) ≤ b R .minus ((0,0),(0,1)) - b L .plus ((0,0),(0,1)) := by
  classical
  obtain ⟨ell, hw⟩ := htest
  choose p q hp hpq hq hwidth hjump using hw
  let m : ℕ → ℕ+ := fun n => ⟨n + 1, Nat.succ_pos n⟩
  let P : ℕ → ℝ := fun n => p (m n)
  let Q : ℕ → ℝ := fun n => q (m n)
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hepos : ∀ n, 0 < e n := by intro n; dsimp [e]; positivity
  have hele : ∀ n, e n ≤ 1 := by
    intro n
    dsimp [e]
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hscale : ∀ n, 1 / ((m n : ℕ+) : ℝ) = e n := by
    intro n
    simp [m, e]
  have hPlo : ∀ n, kappa - e n < P n := by
    intro n
    simpa [P, hscale] using hp (m n)
  have hPQ : ∀ n, P n < Q n := by
    intro n
    change (p (m n) : ℝ) < (q (m n) : ℝ)
    exact_mod_cast hpq (m n)
  have hQhi : ∀ n, Q n < mu + e n := by
    intro n
    simpa [Q, hscale] using hq (m n)
  have hwidth' : ∀ n, Q n - P n < e n := by
    intro n
    simpa [P, Q, hscale] using hwidth (m n)
  have hPmem : ∀ n, P n ∈ Set.Icc (kappa - 1) (mu + 1) := by
    intro n
    constructor <;> linarith [hPlo n, hPQ n, hQhi n, hele n]
  -- Compactness yields a subsequence; the width bound forces the other endpoint to share its limit.
  obtain ⟨a, _, φ, hφ, hP⟩ := isCompact_Icc.tendsto_subseq hPmem
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have heφ : Tendsto (e ∘ φ) atTop (𝓝 0) := he.comp hφ.tendsto_atTop
  have hQ : Tendsto (Q ∘ φ) atTop (𝓝 a) := by
    have hdiff : Tendsto (fun n => Q (φ n) - P (φ n)) atTop (𝓝 0) := by
      apply squeeze_zero' (Filter.Eventually.of_forall (fun n => le_of_lt (sub_pos.mpr (hPQ (φ n)))))
        (Filter.Eventually.of_forall (fun n => le_of_lt (hwidth' (φ n)))) heφ
    have := hdiff.add hP
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using this
  have ha : a ∈ Set.Icc kappa mu := by
    constructor
    · have hh : Tendsto (fun n => kappa - e (φ n)) atTop (𝓝 kappa) := by
        simpa using tendsto_const_nhds.sub heφ
      exact le_of_tendsto_of_tendsto hh hP (Filter.Eventually.of_forall fun n => (hPlo (φ n)).le)
    · have hh : Tendsto (fun n => mu + e (φ n)) atTop (𝓝 mu) := by
        simpa using tendsto_const_nhds.add heφ
      exact le_of_tendsto_of_tendsto hQ hh (Filter.Eventually.of_forall fun n => (hQhi (φ n)).le)
  refine ⟨ell, a, ha, ?_⟩
  intro L R hL hR
  -- Neither endpoint needs to approach from a fixed side of the common limit.
  have hL' := (tendsto_order.mp hP).1 L hL
  have hR' := (tendsto_order.mp hQ).2 R hR
  obtain ⟨n, hnL, hnR⟩ := (hL'.and hR').exists
  have hbound := unitEdge_increment_le b horder hsigned L (P (φ n)) (Q (φ n)) R hnL.le hnR.le
  have hgap := hjump (m (φ n))
  change 1 / (ell : ℝ) < b (Q (φ n)) .minus ((0,0),(0,1)) -
    b (P (φ n)) .plus ((0,0),(0,1)) at hgap
  exact le_trans hgap.le hbound

/-- The sealed definitions `rational_busemann_jump_test` and
`exceptionalUnitEdgeSlopes` agree under the unit-edge order and one-sided limits supplied by
`original_busemann_path_event`. -/
theorem rational_busemann_jump_test_iff_unit_edge_hit
    (b : SignedCocycle) (kappa mu : ℝ) (hinterval : kappa ≤ mu)
    (horder : ∀ a c : ℝ, a < c →
      b a .plus ((0,0),(0,1)) ≤ b c .minus ((0,0),(0,1)))
    (hsigned : ∀ a : ℝ,
      b a .minus ((0,0),(0,1)) ≤ b a .plus ((0,0),(0,1)))
    (hleft : ∀ a : ℝ,
      Tendsto (fun c : ℝ => b c .plus ((0,0),(0,1))) (𝓝[<] a)
        (𝓝 (b a .minus ((0,0),(0,1)))))
    (hright : ∀ a : ℝ,
      Tendsto (fun c : ℝ => b c .minus ((0,0),(0,1))) (𝓝[>] a)
        (𝓝 (b a .plus ((0,0),(0,1))))) :
    rational_busemann_jump_test b kappa mu ↔
      (Set.Icc kappa mu ∩ exceptionalUnitEdgeSlopes b).Nonempty := by
  constructor
  · intro htest
    -- Compactness and cross-order give a uniform lower bound across every outer bracket.
    obtain ⟨ell, a, ha, hbound⟩ := unitEdge_bracket_limit b kappa mu horder hsigned htest
    have hgap : 1 / (ell : ℝ) ≤
        b a .plus ((0,0),(0,1)) - b a .minus ((0,0),(0,1)) := by
      -- Send the left and then the right endpoint to the common limit.
      have hfixed : ∀ R : ℝ, a < R → 1 / (ell : ℝ) ≤
          b R .minus ((0,0),(0,1)) - b a .minus ((0,0),(0,1)) := by
        intro R hR
        apply ge_of_tendsto (tendsto_const_nhds.sub (hleft a))
        filter_upwards [self_mem_nhdsWithin] with L hL
        exact hbound L R hL hR
      apply ge_of_tendsto ((hright a).sub tendsto_const_nhds)
      filter_upwards [self_mem_nhdsWithin] with R hR
      exact hfixed R hR
    have hpos : 0 < 1 / (ell : ℝ) := by positivity
    refine ⟨a, ?_, ?_⟩
    · exact ⟨ha.1, le_trans ha.2 (le_max_right kappa mu) |>.trans_eq (max_eq_right hinterval)⟩
    · change b a .minus ((0,0),(0,1)) < b a .plus ((0,0),(0,1))
      linarith
  · rintro ⟨a, ha, hjump⟩
    -- Approximate the two signed limits by strict rational brackets.
    exact unitEdge_hit_implies_test b kappa mu a ha hjump (hleft a) (hright a)
end KPZErgodicity
end
