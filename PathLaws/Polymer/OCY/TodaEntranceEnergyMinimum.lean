module

public import PathLaws.Polymer.OCY.TodaMarkovAux

@[expose] public section

/-! # Compact sublevels of the Whittaker energy

The coordinate estimate for O'Connell's energy, equation `if`, supplies
compact sublevels for the minimum considered in Section 8.
-/

open Set

namespace PathLaws.Polymer.OCY

/-- Negate every entry and reverse its row, with the zero boundary fixed. -/
def triangleRowReverseNeg (N : ℕ) (u : TriangleCoordinates N) : TriangleCoordinates N :=
  fun a => -u ⟨a.1, a.2.rev⟩

private theorem triangleEntry_reverse_neg (N : ℕ) (u : TriangleCoordinates N)
    (k : Fin (N + 1)) (i : Fin (k.1 + 1)) :
    triangleEntry N 0 (triangleRowReverseNeg N u) k i =
      -triangleEntry N 0 u k i.rev := by
  -- On the fixed bottom row both entries are zero; on free rows use the definition.
  unfold triangleEntry
  split <;> simp only [triangleRowReverseNeg, Pi.zero_apply, neg_zero]

/-- O'Connell, equation `if`: negating and reversing every row preserves the
energy with zero boundary. -/
theorem whittaker_energy_reverse_neg (N : ℕ) (u : TriangleCoordinates N) :
    whittakerEnergy N 0 (triangleRowReverseNeg N u) = whittakerEnergy N 0 u := by
  -- Reversal swaps the left and right edge terms within every row.
  unfold whittakerEnergy
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ i : Fin (k.1 + 1),
        (Real.exp (u ⟨k, i.rev⟩ - triangleEntry N 0 u k.succ i.rev.castSucc) +
          Real.exp (triangleEntry N 0 u k.succ i.rev.succ - u ⟨k, i.rev⟩)) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [triangleRowReverseNeg, triangleEntry_reverse_neg, Fin.rev_castSucc,
            Fin.rev_succ]
          rw [add_comm]
          congr 1 <;> congr 1 <;> ring
    _ = _ := by
      simpa only [Fin.revPerm_apply] using
        (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (k.1 + 1)))
          (fun i => Real.exp (u ⟨k, i⟩ - triangleEntry N 0 u k.succ i.castSucc) +
            Real.exp (triangleEntry N 0 u k.succ i.succ - u ⟨k, i⟩)))

/-- O'Connell, equation `if`: left edge differences determine the free triangle
when the last row is fixed. -/
theorem triangle_eq_of_left_edge_eq (N : ℕ) (x : TodaState N)
    (u v : TriangleCoordinates N)
    (h : ∀ (k : Fin N) (i : Fin (k.1 + 1)),
      u ⟨k, i⟩ - triangleEntry N x u k.succ i.castSucc =
        v ⟨k, i⟩ - triangleEntry N x v k.succ i.castSucc) : u = v := by
  -- Equality at the fixed bottom row propagates along left-parent edges.
  have hrows : ∀ (r : ℕ) (hr : r ≤ N) (i : Fin (r + 1)),
      triangleEntry N x u ⟨r, Nat.lt_succ_of_le hr⟩ i =
        triangleEntry N x v ⟨r, Nat.lt_succ_of_le hr⟩ i := by
    intro r hr
    induction hr using Nat.decreasingInduction with
    | self =>
      intro i
      simp only [triangleEntry, lt_self_iff_false, dite_false]
    | @of_succ r hr ih =>
      intro i
      have hp := ih i.castSucc
      have he := h ⟨r, hr⟩ i
      change triangleEntry N x u (Fin.succ ⟨r, hr⟩) i.castSucc =
        triangleEntry N x v (Fin.succ ⟨r, hr⟩) i.castSucc at hp
      simp only [triangleEntry, dite_eq_left hr]
      linarith only [hp, he]
  -- The entries on free rows are precisely the coordinates.
  funext a
  have hrow := hrows a.1.1 (Nat.le_of_lt a.1.2) a.2
  simpa only [triangleEntry, dite_eq_left a.1.2] using hrow

/-- O'Connell, equation `if`: the zero-boundary energy is strictly convex. -/
theorem strictConvexOn_whittaker_energy (N : ℕ) :
    StrictConvexOn ℝ Set.univ (fun u : TriangleCoordinates N => whittakerEnergy N 0 u) := by
  -- Each edge difference is affine, so each exponential term is convex.
  constructor
  · exact convex_univ
  · intro u _ v _ huv a b ha hb hab
    let m : TriangleCoordinates N := a • u + b • v
    have hentry (k : Fin (N + 1)) (i : Fin (k.1 + 1)) :
        triangleEntry N 0 m k i =
          a * triangleEntry N 0 u k i + b * triangleEntry N 0 v k i := by
      unfold triangleEntry
      split <;> simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, mul_zero, add_zero]
    let L (w : TriangleCoordinates N) (k : Fin N) (i : Fin (k.1 + 1)) : ℝ :=
      w ⟨k, i⟩ - triangleEntry N 0 w k.succ i.castSucc
    let R (w : TriangleCoordinates N) (k : Fin N) (i : Fin (k.1 + 1)) : ℝ :=
      triangleEntry N 0 w k.succ i.succ - w ⟨k, i⟩
    have hL (k : Fin N) (i : Fin (k.1 + 1)) :
        L m k i = a * L u k i + b * L v k i := by
      dsimp only [L, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hentry]
      ring
    have hR (k : Fin N) (i : Fin (k.1 + 1)) :
        R m k i = a * R u k i + b * R v k i := by
      dsimp only [R, m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hentry]
      ring
    have hweak (k : Fin N) (i : Fin (k.1 + 1)) :
        Real.exp (L m k i) + Real.exp (R m k i) ≤
          a * (Real.exp (L u k i) + Real.exp (R u k i)) +
            b * (Real.exp (L v k i) + Real.exp (R v k i)) := by
      rw [hL, hR]
      have hl := convexOn_exp.2 (show L u k i ∈ Set.univ from trivial)
        (show L v k i ∈ Set.univ from trivial) ha.le hb.le hab
      have hr := convexOn_exp.2 (show R u k i ∈ Set.univ from trivial)
        (show R v k i ∈ Set.univ from trivial) ha.le hb.le hab
      simp only [smul_eq_mul] at hl hr
      linarith only [hl, hr]
    -- Left edges separate distinct triangles, making one summand strict.
    have hex : ∃ (k : Fin N) (i : Fin (k.1 + 1)), L u k i ≠ L v k i := by
      by_contra h
      apply huv
      apply triangle_eq_of_left_edge_eq N 0 u v
      simpa only [not_exists, not_not] using h
    obtain ⟨k₀, i₀, hi₀⟩ := hex
    have hstrict : Real.exp (L m k₀ i₀) + Real.exp (R m k₀ i₀) <
        a * (Real.exp (L u k₀ i₀) + Real.exp (R u k₀ i₀)) +
          b * (Real.exp (L v k₀ i₀) + Real.exp (R v k₀ i₀)) := by
      rw [hL, hR]
      have hl := strictConvexOn_exp.2 (show L u k₀ i₀ ∈ Set.univ from trivial)
        (show L v k₀ i₀ ∈ Set.univ from trivial) hi₀ ha hb hab
      have hr := convexOn_exp.2 (show R u k₀ i₀ ∈ Set.univ from trivial)
        (show R v k₀ i₀ ∈ Set.univ from trivial) ha.le hb.le hab
      simp only [smul_eq_mul] at hl hr
      linarith only [hl, hr]
    -- Sum the weak inequalities with the one strict inequality.
    have hsum : (∑ k : Fin N, ∑ i : Fin (k.1 + 1),
        (Real.exp (L m k i) + Real.exp (R m k i))) <
        ∑ k : Fin N, ∑ i : Fin (k.1 + 1),
          (a * (Real.exp (L u k i) + Real.exp (R u k i)) +
            b * (Real.exp (L v k i) + Real.exp (R v k i))) := by
      apply Finset.sum_lt_sum
      · intro k _
        exact Finset.sum_le_sum fun i _ => hweak k i
      · refine ⟨k₀, Finset.mem_univ _, ?_⟩
        exact Finset.sum_lt_sum (fun i _ => hweak k₀ i)
          ⟨i₀, Finset.mem_univ _, hstrict⟩
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    simpa only [whittakerEnergy, Finset.sum_add_distrib, smul_eq_mul, L, R, m] using hsum

/-- O'Connell, Section 8: each zero-boundary energy sublevel is compact. -/
theorem isCompact_whittaker_energy_sublevel (N : ℕ) (c : ℝ) :
    IsCompact {u : TriangleCoordinates N | whittakerEnergy N 0 u ≤ c} := by
  -- Smoothness makes the sublevel closed.
  have hc : Continuous (fun u : TriangleCoordinates N => whittakerEnergy N 0 u) :=
    (contDiff_whittaker_energy N).continuous.comp (continuous_const.prodMk continuous_id)
  have hclosed : IsClosed {u : TriangleCoordinates N | whittakerEnergy N 0 u ≤ c} :=
    isClosed_le hc continuous_const
  -- The coordinate estimate places it inside a product of compact intervals.
  have hbox : IsCompact {u : TriangleCoordinates N |
      ∀ a, u a ∈ Set.Icc (-((N : ℝ) * max c 0)) ((N : ℝ) * max c 0)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  apply hbox.of_isClosed_subset hclosed
  intro u hu a
  have h := whittaker_coordinate_abs_le N 0 u a
  simp only [norm_zero, zero_add] at h
  have hb : |u a| ≤ (N : ℝ) * max c 0 :=
    h.trans (mul_le_mul_of_nonneg_left (le_trans hu (le_max_left c 0)) (Nat.cast_nonneg N))
  exact abs_le.mp hb

/-- O'Connell, Section 8: the zero-boundary energy attains its minimum. -/
theorem exists_whittaker_energy_minimum (N : ℕ) :
    ∃ u : TriangleCoordinates N, ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v := by
  -- Minimize on the compact sublevel containing the zero triangle.
  let f : TriangleCoordinates N → ℝ := fun u => whittakerEnergy N 0 u
  have hc : Continuous f :=
    (contDiff_whittaker_energy N).continuous.comp (continuous_const.prodMk continuous_id)
  have hcompact : IsCompact {u | f u ≤ f 0} :=
    isCompact_whittaker_energy_sublevel N (f 0)
  have hne : {u | f u ≤ f 0}.Nonempty := by
    refine ⟨0, ?_⟩
    change f 0 ≤ f 0
    exact le_rfl
  obtain ⟨u, hu, hmin⟩ := hcompact.exists_isMinOn hne hc.continuousOn
  refine ⟨u, fun v => ?_⟩
  -- Outside the sublevel, the value at zero bounds the competitor from below.
  by_cases hv : f v ≤ f 0
  · exact hmin hv
  · exact le_trans hu (le_of_not_ge hv)

/-- O'Connell, Section 8: the zero-boundary energy has a unique minimizer. -/
theorem existsUnique_whittaker_energy_minimum (N : ℕ) :
    ∃! u : TriangleCoordinates N,
      ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v := by
  obtain ⟨u, hu⟩ := exists_whittaker_energy_minimum N
  refine ⟨u, hu, ?_⟩
  intro v hv
  -- Strict convexity identifies the two global minima on the whole state space.
  exact ((strictConvexOn_whittaker_energy N).eq_of_isMinOn
    (isMinOn_univ_iff.mpr hu) (isMinOn_univ_iff.mpr hv) trivial trivial).symm

/-- O'Connell, Section 8: the unique zero-boundary minimizer is fixed by
negation and row reversal. -/
theorem whittaker_energy_minimum_reverse_neg (N : ℕ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v) :
    triangleRowReverseNeg N u = u := by
  -- Energy invariance makes the transformed triangle another minimizer.
  have hr : ∀ v, whittakerEnergy N 0 (triangleRowReverseNeg N u) ≤
      whittakerEnergy N 0 v := by
    intro v
    rw [whittaker_energy_reverse_neg]
    exact hu v
  obtain ⟨w, _, huniq⟩ := existsUnique_whittaker_energy_minimum N
  exact (huniq _ hr).trans (huniq _ hu).symm

/-- O'Connell, Section 8: at positive rank the first-row entry of the
zero-boundary minimizer is zero. -/
theorem whittaker_energy_minimum_first_row (N : ℕ) (u : TriangleCoordinates (N + 1))
    (hu : ∀ v, whittakerEnergy (N + 1) 0 u ≤ whittakerEnergy (N + 1) 0 v) :
    u ⟨0, 0⟩ = 0 := by
  -- The first row is a singleton, hence reversal fixes its index.
  have h := congrFun (whittaker_energy_minimum_reverse_neg (N + 1) u hu) ⟨0, 0⟩
  change -u ⟨0, (0 : Fin 1).rev⟩ = u ⟨0, 0⟩ at h
  have hi : (0 : Fin 1).rev = 0 := Subsingleton.elim _ _
  rw [hi] at h
  exact CharZero.neg_eq_self_iff.mp h

/-- O'Connell, Section 8: the rank-zero triangle has only one point. -/
theorem triangleCoordinates_zero_eq (u v : TriangleCoordinates 0) : u = v := by
  -- There are no free rows at rank zero.
  funext a
  exact Fin.elim0 a.1

end PathLaws.Polymer.OCY

end
