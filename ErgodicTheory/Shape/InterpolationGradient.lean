module

public import ErgodicTheory.Shape.MultilinearInterpolation

/-! Measurability and corner-edge bounds for the gradient in the independent lattice input to `lm:Bus54`. -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace ErgodicTheory.Shape

/-- Fractional coordinates lie in the unit interval; independent lattice input to `lm:Bus54`. -/
theorem fraction_mem_Ico {d : ℕ} (x : Point d) (i : Fin d) :
    fraction x i ∈ Ico (0 : ℝ) 1 := by
  refine ⟨sub_nonneg.mpr (Int.floor_le _), ?_⟩
  exact Int.fract_lt_one (x i)

/-- The gradient of the interpolant is measurable; independent lattice input to `lm:Bus54`. -/
theorem measurable_gradient {d : ℕ} (g : Lattice d → ℝ) :
    Measurable (gradient g) := by
  classical
  have hf (i : Fin d) : Measurable (fun x : Point d => fraction x i) :=
    (measurable_pi_apply i).sub
      ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
        (measurable_pi_apply i).floor)
  have hc (b : Fin d → Bool) : Measurable (fun x : Point d => corner x b) := by
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply i).floor.add_const _
  apply Measurable.of_eval
  intro i
  unfold gradient
  apply Finset.measurable_sum
  intro b _
  split_ifs
  · exact measurable_const
  · apply Measurable.mul
    · apply Finset.measurable_prod
      intro j _
      split_ifs
      · exact hf j
      · exact (hf j).const_sub 1
    · exact (measurable_of_countable (edgeDifference g · i)).comp (hc b)

/-- The convex weight of a positive coordinate edge; independent lattice input to `lm:Bus54`. -/
def edgeWeight {d : ℕ} (x : Point d) (i : Fin d) (b : Fin d → Bool) : ℝ :=
  ∏ j, if j = i then (if b j then 0 else 1)
    else if b j then fraction x j else 1 - fraction x j

/-- Edge weights are nonnegative; independent lattice input to `lm:Bus54`. -/
theorem edgeWeight_nonneg {d : ℕ} (x : Point d) (i : Fin d)
    (b : Fin d → Bool) : 0 ≤ edgeWeight x i b := by
  apply Finset.prod_nonneg
  intro j _
  have hf : 0 ≤ fraction x j := sub_nonneg.mpr (Int.floor_le _)
  have hf' : fraction x j ≤ 1 := by
    unfold fraction
    linarith only [Int.lt_floor_add_one (x j)]
  split_ifs <;> positivity

/-- The edge weights sum to one; independent lattice input to `lm:Bus54`. -/
theorem sum_edgeWeight {d : ℕ} (x : Point d) (i : Fin d) :
    ∑ b : Fin d → Bool, edgeWeight x i b = 1 := by
  classical
  unfold edgeWeight
  rw [← Fintype.prod_sum (fun (j : Fin d) (t : Bool) =>
    if j = i then (if t then (0 : ℝ) else 1)
    else if t then fraction x j else 1 - fraction x j)]
  apply Finset.prod_eq_one
  intro j _
  by_cases hj : j = i <;> simp [hj]

/-- Edge weights are at most one; independent lattice input to `lm:Bus54`. -/
theorem edgeWeight_le_one {d : ℕ} (x : Point d) (i : Fin d)
    (b : Fin d → Bool) : edgeWeight x i b ≤ 1 := by
  classical
  rw [← sum_edgeWeight x i]
  exact Finset.single_le_sum (fun c _ => edgeWeight_nonneg x i c) (Finset.mem_univ b)

/-- The gradient is a convex combination of coordinate edges;
independent lattice input to `lm:Bus54`. -/
theorem gradient_eq_sum_edgeWeight {d : ℕ} (g : Lattice d → ℝ)
    (x : Point d) (i : Fin d) :
    gradient g x i = ∑ b, edgeWeight x i b * edgeDifference g (corner x b) i := by
  classical
  apply Finset.sum_congr rfl
  intro b _
  unfold edgeWeight
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase]
  have hprod :
      (∏ j ∈ Finset.univ.erase i,
        if j = i then (if b j then (0 : ℝ) else 1)
        else if b j then fraction x j else 1 - fraction x j) =
      ∏ j ∈ Finset.univ.erase i,
        if b j then fraction x j else 1 - fraction x j := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [hprod]
  cases b i <;> simp

/-- Convexity bounds a coordinate gradient power by its edge powers;
independent lattice input to `lm:Bus54`. -/
theorem gradient_coordinate_rpow_le {d : ℕ} (g : Lattice d → ℝ)
    (x : Point d) (i : Fin d) (q : ℝ) (hq : 1 ≤ q) :
    |gradient g x i| ^ q ≤ ∑ b, |edgeDifference g (corner x b) i| ^ q := by
  classical
  -- Take absolute values before applying Jensen to the convex edge weights.
  have habs : |gradient g x i| ≤
      ∑ b, edgeWeight x i b * |edgeDifference g (corner x b) i| := by
    rw [gradient_eq_sum_edgeWeight]
    calc
      _ ≤ ∑ b, |edgeWeight x i b * edgeDifference g (corner x b) i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp only [abs_mul, abs_of_nonneg (edgeWeight_nonneg x i _)]
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow
    (s := Finset.univ) (edgeWeight x i)
    (fun b => |edgeDifference g (corner x b) i|)
    (fun b _ => edgeWeight_nonneg x i b) (sum_edgeWeight x i)
    (fun b _ => abs_nonneg _) hq
  calc
    _ ≤ (∑ b, edgeWeight x i b * |edgeDifference g (corner x b) i|) ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) habs (le_trans zero_le_one hq)
    _ ≤ ∑ b, edgeWeight x i b * |edgeDifference g (corner x b) i| ^ q := hjensen
    _ ≤ _ := Finset.sum_le_sum fun b _ =>
      mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) (edgeWeight_le_one x i b)

/-- The full gradient power is controlled by the corner edge powers;
independent lattice input to `lm:Bus54`. -/
theorem gradient_rpow_le {d : ℕ} (g : Lattice d → ℝ)
    (x : Point d) (q : ℝ) (hq : 1 ≤ q) :
    ‖gradient g x‖ ^ q ≤ ∑ i, ∑ b, |edgeDifference g (corner x b) i| ^ q := by
  classical
  by_cases hd : d = 0
  · subst d
    have hz : gradient g x = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero, Real.zero_rpow (by linarith : q ≠ 0)]
    simp
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
      Finset.univ_nonempty (fun i => ‖gradient g x i‖₊)
    have heq : ‖gradient g x‖ = |gradient g x i| := by
      change ((Finset.univ.sup (fun j => ‖gradient g x j‖₊) : ℝ≥0) : ℝ) = _
      rw [hi]
      exact Real.norm_eq_abs _
    rw [heq]
    exact (gradient_coordinate_rpow_le g x i q hq).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun (b : Fin d → Bool) _ =>
        Real.rpow_nonneg (abs_nonneg (edgeDifference g (corner x b) j)) q) (Finset.mem_univ i))

/-- The first-power gradient bound is the power estimate at exponent one;
it supplies the independent lattice input to `lm:Bus54`. -/
theorem norm_gradient_le_edges {d : ℕ} (g : Lattice d → ℝ) (x : Point d) :
    ‖gradient g x‖ ≤ ∑ i, ∑ b : Fin d → Bool, |edgeDifference g (corner x b) i| := by
  simpa only [Real.rpow_one] using gradient_rpow_le g x 1 le_rfl

/-- Only finitely many lattice cubes meet a compact set, so its interpolant gradient
is bounded there; independent lattice input to `lm:Bus54`. -/
theorem gradient_boundedOn_compact {d : ℕ} (g : Lattice d → ℝ)
    {S : Set (Point d)} (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ‖gradient g x‖ ≤ C := by
  classical
  let cubes := fun z : Lattice d =>
    {x : Point d | ∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ (z i : ℝ) + 1}
  have hfinite : {z | (cubes z ∩ S).Nonempty}.Finite :=
    (locallyFinite_lattice_cubes d).finite_nonempty_inter_compact hS
  let A : Lattice d → ℝ := fun z =>
    ∑ i, ∑ b : Fin d → Bool,
      |edgeDifference g (fun j => z j + if b j then 1 else 0) i|
  refine ⟨∑ z ∈ hfinite.toFinset, A z, by dsimp [A]; positivity, ?_⟩
  intro x hx
  let z : Lattice d := fun i => ⌊x i⌋
  have hz : z ∈ hfinite.toFinset := by
    apply hfinite.mem_toFinset.mpr
    exact ⟨x, (fun i => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩), hx⟩
  calc
    ‖gradient g x‖ ≤ A z := norm_gradient_le_edges g x
    _ ≤ ∑ z ∈ hfinite.toFinset, A z :=
      Finset.single_le_sum (fun w _ => by dsimp [A]; positivity) hz

end ErgodicTheory.Shape
end
