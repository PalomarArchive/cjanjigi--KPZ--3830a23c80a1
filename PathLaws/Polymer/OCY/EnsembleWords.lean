module

public import PathLaws.Polymer.OCY.EnsembleRSK

@[expose] public section

/-! # Admissible words for the geometric RSK transform

Source: O'Connell 0910.0069, the reduced-word argument preceding `sym`.
Shifted entrance exponents are finite labels. Increasing adjacent labels may
be swapped, and the resulting normalized path has its literal integral graph.
-/

open MeasureTheory Set

namespace PathLaws.Polymer.OCY

/-- Shifted finite labels encode the entrance exponents in the reduced-word
argument preceding O'Connell `sym`. -/
def entranceSlopes (N : ℕ) (d : Fin (N + 1) → Fin (N + 1)) (k : Fin (N + 1)) : ℤ :=
  ((d k).1 : ℤ) - k.1

/-- Swapping the labels at one elementary index preceding O'Connell `sym`. -/
def swapLabels (N : ℕ) (d : Fin (N + 1) → Fin (N + 1)) (i : Fin N) :
    Fin (N + 1) → Fin (N + 1) := d ∘ Equiv.swap i.castSucc i.succ

/-- Entrance exponents determine the finite labels in the reduced-word
argument preceding O'Connell `sym`. -/
theorem entranceSlopes_injective (N : ℕ) : Function.Injective (entranceSlopes N) := by
  intro d e h
  funext k
  apply Fin.ext
  have H := congrFun h k
  simp only [entranceSlopes] at H
  omega

/-- Swapping two labels gives the elementary exponent update in the
reduced-word argument preceding O'Connell `sym`. -/
theorem entranceSlopes_swap (N : ℕ) (d : Fin (N + 1) → Fin (N + 1)) (i : Fin N) :
    entranceSlopes N (swapLabels N d i) = fun k => entranceSlopes N d k +
      (entranceSlopes N d i.succ - entranceSlopes N d i.castSucc + 1) *
        ((Pi.single i.castSucc 1 : Fin (N + 1) → ℤ) k -
          (Pi.single i.succ 1 : Fin (N + 1) → ℤ) k) := by
  funext k
  have hne : i.castSucc ≠ i.succ := by
    intro he
    have := congrArg Fin.val he
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega
  by_cases hl : k = i.castSucc
  · subst k
    simp only [swapLabels, entranceSlopes, Function.comp_apply, Equiv.swap_apply_left,
      Pi.single_apply, ite_true, ite_eq_right hne, sub_zero, mul_one,
      Fin.val_succ, Fin.val_castSucc]
    omega
  · by_cases hr : k = i.succ
    · subst k
      simp only [swapLabels, entranceSlopes, Function.comp_apply, Equiv.swap_apply_right,
        Pi.single_apply, ite_true, ite_eq_right hne.symm, zero_sub, mul_neg_one,
        Fin.val_succ, Fin.val_castSucc]
      omega
    · simp only [swapLabels, entranceSlopes, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hl hr, Pi.single_apply, ite_eq_right hl,
        ite_eq_right hr, sub_self, mul_zero, add_zero]

/-- Increasing labels give a nonnegative entrance power, and an elementary
step swaps those labels in the reduced-word argument preceding O'Connell `sym`. -/
theorem exists_entrance_step (N : ℕ) (d : Fin (N + 1) → Fin (N + 1))
    (i : Fin N) (hi : d i.castSucc < d i.succ) (f : InputPaths N) :
    ∃ g : InputPaths N, elementary_transform N i (logLift N (entranceSlopes N d) f)
      (logLift N (entranceSlopes N (swapLabels N d i)) g) := by
  let p : ℕ := (d i.succ).1 - (d i.castSucc).1 - 1
  have hgap : entranceSlopes N d i.succ - entranceSlopes N d i.castSucc = (p : ℤ) := by
    simp only [entranceSlopes, Fin.val_succ, Fin.val_castSucc]
    have hi' : (d i.castSucc).1 < (d i.succ).1 := hi
    dsimp only [p]
    omega
  let J := normalizedIntegral p (f i.succ - f i.castSucc)
  let g : InputPaths N := fun k => ⟨fun t => f k t + Real.log (J.1 t) *
    ((Pi.single i.castSucc 1 : Fin (N + 1) → ℝ) k -
      (Pi.single i.succ 1 : Fin (N + 1) → ℝ) k), by
      exact (f k).continuous.add ((J.1.continuous.log (fun t => (J.2 t).2.1.ne')).mul
        continuous_const)⟩
  have hswap : entranceSlopes N (swapLabels N d i) = fun k => entranceSlopes N d k +
      (p + 1 : ℤ) * ((Pi.single i.castSucc 1 : Fin (N + 1) → ℤ) k -
        (Pi.single i.succ 1 : Fin (N + 1) → ℤ) k) := by
    funext k
    have hne : i.castSucc ≠ i.succ := by
      intro he
      have := congrArg Fin.val he
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      omega
    by_cases hl : k = i.castSucc
    · subst k
      simp only [swapLabels, entranceSlopes, Function.comp_apply, Equiv.swap_apply_left,
        Pi.single_apply, ite_true, ite_eq_right hne, sub_zero, mul_one]
      simp only [entranceSlopes, Fin.val_succ, Fin.val_castSucc] at hgap
      omega
    · by_cases hr : k = i.succ
      · subst k
        simp only [swapLabels, entranceSlopes, Function.comp_apply, Equiv.swap_apply_right,
          Pi.single_apply, ite_true, ite_eq_right hne.symm, zero_sub, mul_neg_one]
        simp only [entranceSlopes, Fin.val_succ, Fin.val_castSucc] at hgap
        omega
      · simp only [swapLabels, entranceSlopes, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hl hr, Pi.single_apply, ite_eq_right hl,
          ite_eq_right hr, sub_self, mul_zero, add_zero]
  have heq : (fun s : PositiveTime => Real.exp
      (logLift N (entranceSlopes N d) f i.succ s -
        logLift N (entranceSlopes N d) f i.castSucc s)) =
      fun s : PositiveTime => s.1 ^ p * Real.exp ((f i.succ - f i.castSucc) s.1.toNNReal) := by
    funext s
    have hg : (entranceSlopes N d i.succ : ℝ) -
        (entranceSlopes N d i.castSucc : ℝ) = (p : ℝ) := by exact_mod_cast hgap
    change Real.exp ((entranceSlopes N d i.succ : ℝ) * Real.log s.1 + f i.succ s.1.toNNReal -
      ((entranceSlopes N d i.castSucc : ℝ) * Real.log s.1 + f i.castSucc s.1.toNNReal)) = _
    rw [show (entranceSlopes N d i.succ : ℝ) * Real.log s.1 + f i.succ s.1.toNNReal -
        ((entranceSlopes N d i.castSucc : ℝ) * Real.log s.1 + f i.castSucc s.1.toNNReal) =
        (p : ℝ) * Real.log s.1 + (f i.succ s.1.toNNReal - f i.castSucc s.1.toNNReal) by
      rw [← hg]; ring]
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log s.2]
    rfl
  refine ⟨g, fun t => ?_⟩
  obtain ⟨hi, hp, hv⟩ := power_integral_normalization p (f i.succ - f i.castSucc) t
  rw [heq]
  refine ⟨hi, hp, fun k => ?_⟩
  have hl : Real.log (∫ s in Iic t, s.1 ^ p * Real.exp ((f i.succ - f i.castSucc) s.1.toNNReal)
      ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) =
      (p + 1 : ℝ) * Real.log t.1 + Real.log (J.1 t.1.toNNReal) := by
    rw [hv, Real.log_mul (pow_pos t.2 _).ne' (J.2 _).2.1.ne', Real.log_pow]
    push_cast
    rfl
  rw [hl, hswap]
  simp only [logLift, g, ContinuousMap.coe_mk, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_one, Int.cast_sub, Pi.single_apply]
  split_ifs <;> norm_num <;> ring

/-- A normalized path together with its finite entrance labels, used in the
reduced-word argument preceding O'Connell `sym`. -/
structure EntranceState (N : ℕ) where
  labels : Fin (N + 1) → Fin (N + 1)
  paths : EnsemblePaths N
  remainder : ∃ f : InputPaths N, paths = logLift N (entranceSlopes N labels) f

/-- Equality of the labels and paths determines the state in the reduced-word
argument preceding O'Connell `sym`. -/
theorem EntranceState.ext {N : ℕ} {x y : EntranceState N}
    (hd : x.labels = y.labels) (hp : x.paths = y.paths) : x = y := by
  cases x
  cases y
  cases hd
  cases hp
  rfl

/-- An admissible elementary step in the reduced-word argument preceding
O'Connell `sym`: the labels increase before being swapped. -/
def EntranceStep {N : ℕ} (x y : EntranceState N) : Prop :=
  ∃ i : Fin N, x.labels i.castSucc < x.labels i.succ ∧
    y.labels = swapLabels N x.labels i ∧ elementary_transform N i x.paths y.paths

/-- Every increasing adjacent label pair admits its guarded elementary step
in the reduced-word argument preceding O'Connell `sym`. -/
theorem EntranceState.step {N : ℕ} (x : EntranceState N) (i : Fin N)
    (hi : x.labels i.castSucc < x.labels i.succ) :
    ∃ y : EntranceState N, y.labels = swapLabels N x.labels i ∧
      elementary_transform N i x.paths y.paths := by
  obtain ⟨f, hf⟩ := x.remainder
  obtain ⟨g, hg⟩ := exists_entrance_step N x.labels i hi f
  exact ⟨⟨swapLabels N x.labels i, logLift N _ g, ⟨g, rfl⟩⟩, rfl, hf ▸ hg⟩

/-- An admissible exponential gap extends continuously to time zero in the
reduced-word argument preceding O'Connell `sym`. -/
theorem EntranceState.gap {N : ℕ} (x : EntranceState N) (i : Fin N)
    (hi : x.labels i.castSucc < x.labels i.succ) :
    ∃ F : C(ℝ, ℝ), (∀ s : PositiveTime,
      Real.exp (x.paths i.succ s - x.paths i.castSucc s) = F s.1) ∧
      ∀ s : ℝ, 0 ≤ s → 0 ≤ F s := by
  obtain ⟨f, hf⟩ := x.remainder
  let p : ℕ := (x.labels i.succ).1 - (x.labels i.castSucc).1 - 1
  have hgap : entranceSlopes N x.labels i.succ - entranceSlopes N x.labels i.castSucc =
      (p : ℤ) := by
    have hi' : (x.labels i.castSucc).1 < (x.labels i.succ).1 := hi
    simp only [entranceSlopes, Fin.val_succ, Fin.val_castSucc]
    dsimp only [p]
    omega
  refine ⟨⟨fun s => (s.toNNReal : ℝ) ^ p * Real.exp
      ((f i.succ - f i.castSucc) s.toNNReal), by fun_prop⟩, fun s => ?_, fun s _ => ?_⟩
  · rw [hf]
    have hg : (entranceSlopes N x.labels i.succ : ℝ) -
        (entranceSlopes N x.labels i.castSucc : ℝ) = (p : ℝ) := by exact_mod_cast hgap
    change Real.exp ((entranceSlopes N x.labels i.succ : ℝ) * Real.log s.1 + f i.succ s.1.toNNReal -
      ((entranceSlopes N x.labels i.castSucc : ℝ) * Real.log s.1 + f i.castSucc s.1.toNNReal)) = _
    rw [show (entranceSlopes N x.labels i.succ : ℝ) * Real.log s.1 + f i.succ s.1.toNNReal -
        ((entranceSlopes N x.labels i.castSucc : ℝ) * Real.log s.1 + f i.castSucc s.1.toNNReal) =
        (p : ℝ) * Real.log s.1 + (f i.succ s.1.toNNReal - f i.castSucc s.1.toNNReal) by
      rw [← hg]; ring]
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log s.2]
    simp only [ContinuousMap.coe_mk, Real.coe_toNNReal _ s.2.le,
      ContinuousMap.sub_apply]
  · exact mul_nonneg (pow_nonneg (NNReal.coe_nonneg _) _) (Real.exp_pos _).le

/-- The final labels of a word in the reduced-word argument preceding
O'Connell `sym`. -/
def wordLabels (N : ℕ) : List (Fin N) → (Fin (N + 1) → Fin (N + 1)) →
    (Fin (N + 1) → Fin (N + 1))
  | [], d => d
  | i :: w, d => wordLabels N w (swapLabels N d i)

/-- Admissible words swap increasing adjacent labels at every stage, as in
the reduced-word argument preceding O'Connell `sym`. -/
def admissibleWord (N : ℕ) : List (Fin N) → (Fin (N + 1) → Fin (N + 1)) → Prop
  | [], _ => True
  | i :: w, d => d i.castSucc < d i.succ ∧ admissibleWord N w (swapLabels N d i)

/-- Concatenating words composes their label permutations in the reduced-word
argument preceding O'Connell `sym`. -/
theorem wordLabels_append (N : ℕ) (a b : List (Fin N)) (d : Fin (N + 1) → Fin (N + 1)) :
    wordLabels N (a ++ b) d = wordLabels N b (wordLabels N a d) := by
  induction a generalizing d with
  | nil => rfl
  | cons i a ih => exact ih (swapLabels N d i)

/-- Admissibility propagates across concatenated words in the reduced-word
argument preceding O'Connell `sym`. -/
theorem admissibleWord_append (N : ℕ) (a b : List (Fin N)) (d : Fin (N + 1) → Fin (N + 1)) :
    admissibleWord N (a ++ b) d ↔
      admissibleWord N a d ∧ admissibleWord N b (wordLabels N a d) := by
  induction a generalizing d with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons i a ih => simp only [List.cons_append, admissibleWord, wordLabels, ih, and_assoc]

/-- Reversal and complementation of entrance labels in O'Connell `sym`. -/
def reverseLabels (N : ℕ) (d : Fin (N + 1) → Fin (N + 1)) : Fin (N + 1) → Fin (N + 1) :=
  fun k => (d k.rev).rev

/-- Label reversal conjugates an elementary swap to its reflected index in
the reduced-word argument preceding O'Connell `sym`. -/
theorem reverseLabels_swap (N : ℕ) (d : Fin (N + 1) → Fin (N + 1)) (i : Fin N) :
    reverseLabels N (swapLabels N d i) = swapLabels N (reverseLabels N d) i.rev := by
  funext k
  have H := congrArg (fun e : Equiv.Perm (Fin (N + 1)) => e k)
    (Equiv.swap_apply_apply Fin.revPerm i.castSucc i.succ)
  change Equiv.swap i.castSucc.rev i.succ.rev k =
    (Equiv.swap i.castSucc i.succ k.rev).rev at H
  rw [Fin.rev_castSucc, Fin.rev_succ] at H
  change (d (Equiv.swap i.castSucc i.succ k.rev)).rev =
    (d (Equiv.swap i.rev.castSucc i.rev.succ k).rev).rev
  rw [Equiv.swap_comm] at H
  rw [H, Fin.rev_rev]

/-- Reflecting an admissible word preserves every entrance guard and reflects
its final labels in the reduced-word argument preceding O'Connell `sym`. -/
theorem admissibleWord_reflect (N : ℕ) (w : List (Fin N))
    (d : Fin (N + 1) → Fin (N + 1)) (hw : admissibleWord N w d) :
    admissibleWord N (w.map Fin.rev) (reverseLabels N d) ∧
      wordLabels N (w.map Fin.rev) (reverseLabels N d) = reverseLabels N (wordLabels N w d) := by
  induction w generalizing d with
  | nil => exact ⟨trivial, rfl⟩
  | cons i w ih =>
    obtain ⟨ha, hd⟩ := ih (swapLabels N d i) hw.2
    rw [reverseLabels_swap] at ha hd
    have hi : reverseLabels N d i.rev.castSucc < reverseLabels N d i.rev.succ := by
      simpa only [reverseLabels, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev,
        Fin.rev_lt_rev] using hw.1
    exact ⟨⟨hi, ha⟩, hd⟩

/-- Every admissible word has a normalized output and a chain of admissible
steps in the reduced-word argument preceding O'Connell `sym`. -/
theorem EntranceState.word {N : ℕ} (x : EntranceState N) (w : List (Fin N))
    (hw : admissibleWord N w x.labels) :
    ∃ y : EntranceState N, y.labels = wordLabels N w x.labels ∧
      transform_steps N w x.paths y.paths ∧ Relation.ReflTransGen EntranceStep x y := by
  induction w generalizing x with
  | nil => exact ⟨x, rfl, rfl, .refl⟩
  | cons i w ih =>
    obtain ⟨y, hd, hy⟩ := x.step i hw.1
    obtain ⟨z, hz, hsteps, hchain⟩ := ih y (hd.symm ▸ hw.2)
    refine ⟨z, ?_, ⟨y.paths, hy, hsteps⟩, hchain.head ⟨i, hw.1, hd, hy⟩⟩
    exact hz.trans (congrArg (wordLabels N w) hd)

/-- Adjacent increasing label swaps strictly decrease a finite weighted sum,
so the reduced-word argument preceding O'Connell `sym` terminates. -/
theorem entranceStep_decreases {N : ℕ} {x y : EntranceState N} (h : EntranceStep x y) :
    (∑ k : Fin (N + 1), k.1 * (y.labels k).1) <
      ∑ k : Fin (N + 1), k.1 * (x.labels k).1 := by
  classical
  obtain ⟨i, hi, hd, _⟩ := h
  let a := i.castSucc
  let b := i.succ
  have hne : b ≠ a := by
    intro he
    have := congrArg Fin.val he
    simp only [a, b, Fin.val_succ, Fin.val_castSucc] at this
    omega
  let S : Finset (Fin (N + 1)) := (Finset.univ.erase a).erase b
  have hsum (d : Fin (N + 1) → Fin (N + 1)) :
      (∑ k : Fin (N + 1), k.1 * (d k).1) =
        (∑ k ∈ S, k.1 * (d k).1) + b.1 * (d b).1 + a.1 * (d a).1 := by
    have H1 := Finset.sum_erase_add Finset.univ (fun k : Fin (N + 1) => k.1 * (d k).1)
      (Finset.mem_univ a)
    have H2 := Finset.sum_erase_add (Finset.univ.erase a)
      (fun k : Fin (N + 1) => k.1 * (d k).1) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩)
    dsimp only [S]
    omega
  have hrest : (∑ k ∈ S, k.1 * (y.labels k).1) = ∑ k ∈ S, k.1 * (x.labels k).1 := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkb := (Finset.mem_erase.mp hk).1
    have hka := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    change k ≠ i.castSucc at hka
    change k ≠ i.succ at hkb
    rw [hd]
    simp only [swapLabels, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hka hkb]
  have hleft : y.labels a = x.labels b := by
    rw [hd]
    exact congrArg x.labels (Equiv.swap_apply_left _ _)
  have hright : y.labels b = x.labels a := by
    rw [hd]
    exact congrArg x.labels (Equiv.swap_apply_right _ _)
  rw [hsum y.labels, hsum x.labels, hrest, hleft, hright]
  have hi' : (x.labels a).1 < (x.labels b).1 := hi
  simp only [a, b, Fin.val_succ, Fin.val_castSucc] at hi' ⊢
  nlinarith only [hi']

/-- Disjoint increasing swaps form a diamond in the reduced-word argument
preceding O'Connell `sym`. -/
theorem entrance_disjoint_words (N : ℕ) (d : Fin (N + 1) → Fin (N + 1))
    (i j : Fin N) (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1)
    (hi : d i.castSucc < d i.succ) (hj : d j.castSucc < d j.succ) :
    admissibleWord N [i, j] d ∧ admissibleWord N [j, i] d ∧
      wordLabels N [i, j] d = wordLabels N [j, i] d := by
  have hne (a b : Fin (N + 1))
      (ha : a = i.castSucc ∨ a = i.succ) (hb : b = j.castSucc ∨ b = j.succ) : a ≠ b := by
    intro he
    have heval := congrArg Fin.val he
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at heval <;> omega
  have h1 := hne _ _ (Or.inl rfl) (Or.inl rfl)
  have h2 := hne _ _ (Or.inl rfl) (Or.inr rfl)
  have h3 := hne _ _ (Or.inr rfl) (Or.inl rfl)
  have h4 := hne _ _ (Or.inr rfl) (Or.inr rfl)
  refine ⟨⟨hi, ?_, trivial⟩, ⟨hj, ?_, trivial⟩, ?_⟩
  · simpa only [swapLabels, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm,
      Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm] using hj
  · simpa only [swapLabels, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne h1 h2,
      Equiv.swap_apply_of_ne_of_ne h3 h4] using hi
  · funext k
    simp only [wordLabels, swapLabels, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all only <;> omega

/-- Two adjacent increasing swaps give the two admissible three-step words
of the braid relation preceding O'Connell `sym`, with the same final labels. -/
theorem entrance_adjacent_words (N : ℕ) (d : Fin (N + 1) → Fin (N + 1))
    (i j : Fin N) (hij : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hi : d i.castSucc < d i.succ) (hj : d j.castSucc < d j.succ) :
    admissibleWord N [i, j, i] d ∧ admissibleWord N [j, i, j] d ∧
      wordLabels N [i, j, i] d = wordLabels N [j, i, j] d := by
  have hne : i.castSucc ≠ i.succ := by
    intro he
    have := congrArg Fin.val he
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega
  have hne' : j.castSucc ≠ j.succ := by
    intro he
    have := congrArg Fin.val he
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega
  have braid (a b c : Fin (N + 1)) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
      Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
        Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
    have H1 := Equiv.swap_mul_swap_mul_swap (x := c) (y := b) (z := a) hbc.symm hac.symm
    rw [Equiv.swap_comm b a, Equiv.swap_comm c b] at H1
    have H2 := Equiv.swap_mul_swap_mul_swap (x := a) (y := b) (z := c) hab hac
    rw [Equiv.swap_comm c a] at H2
    exact H1.trans H2.symm
  rcases hij with hij | hij
  · have he : i.succ = j.castSucc := Fin.ext hij
    have hfar : i.castSucc ≠ j.succ := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      omega
    have hic := hi.trans (he ▸ hj)
    have hab : i.castSucc ≠ j.castSucc := he ▸ hne
    have hi' : d i.castSucc < d j.castSucc := he ▸ hi
    refine ⟨?_, ?_, ?_⟩
    · simpa only [admissibleWord, swapLabels, Function.comp_apply, he,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab hfar,
        Equiv.swap_apply_of_ne_of_ne hfar.symm hne'.symm, and_true] using ⟨hi', hic, hj⟩
    · simpa only [admissibleWord, swapLabels, Function.comp_apply, he,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab hfar,
        Equiv.swap_apply_of_ne_of_ne hfar.symm hne'.symm, and_true] using ⟨hj, hic, hi'⟩
    · funext k
      simp only [wordLabels, swapLabels, Function.comp_apply, he]
      exact congrArg (fun e : Equiv.Perm (Fin (N + 1)) => d (e k))
        (braid i.castSucc j.castSucc j.succ hab hne' hfar)
  · have he : j.succ = i.castSucc := Fin.ext hij
    have hfar : j.castSucc ≠ i.succ := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      omega
    have hjc := hj.trans (he ▸ hi)
    have hab : j.castSucc ≠ i.castSucc := he ▸ hne'
    have hj' : d j.castSucc < d i.castSucc := he ▸ hj
    refine ⟨?_, ?_, ?_⟩
    · simpa only [admissibleWord, swapLabels, Function.comp_apply, he,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab hfar,
        Equiv.swap_apply_of_ne_of_ne hfar.symm hne.symm, and_true] using ⟨hi, hjc, hj'⟩
    · simpa only [admissibleWord, swapLabels, Function.comp_apply, he,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab hfar,
        Equiv.swap_apply_of_ne_of_ne hfar.symm hne.symm, and_true] using ⟨hj', hjc, hi⟩
    · funext k
      simp only [wordLabels, swapLabels, Function.comp_apply, he]
      exact congrArg (fun e : Equiv.Perm (Fin (N + 1)) => d (e k))
        (braid j.castSucc i.castSucc i.succ hab hne hfar).symm

/-- The elementary commutation and braid relations give local confluence of
admissible normalized paths in the reduced-word argument preceding O'Connell `sym`.
The entrance certificates for the braid relation are proved from the labels. -/
theorem entranceStep_local_join {N : ℕ} (x y z : EntranceState N)
    (hxy : EntranceStep x y) (hxz : EntranceStep x z) :
    Relation.Join (Relation.ReflTransGen EntranceStep) y z := by
  obtain ⟨i, hi, hy, hiy⟩ := hxy
  obtain ⟨j, hj, hz, hjz⟩ := hxz
  have lift (a b : List (Fin N)) (ha : admissibleWord N (i :: a) x.labels)
      (hb : admissibleWord N (j :: b) x.labels)
      (hd : wordLabels N (i :: a) x.labels = wordLabels N (j :: b) x.labels)
      (hp : ∀ u v : EnsemblePaths N, transform_steps N (i :: a) x.paths u →
        transform_steps N (j :: b) x.paths v → u = v) :
      Relation.Join (Relation.ReflTransGen EntranceStep) y z := by
    obtain ⟨u, hdu, hu, hyu⟩ := y.word a (hy.symm ▸ ha.2)
    obtain ⟨v, hdv, hv, hzv⟩ := z.word b (hz.symm ▸ hb.2)
    have heq : u = v := EntranceState.ext
      ((hdu.trans (congrArg (wordLabels N a) hy)).trans
        (hd.trans (hdv.trans (congrArg (wordLabels N b) hz)).symm))
      (hp u.paths v.paths ⟨y.paths, hiy, hu⟩ ⟨z.paths, hjz, hv⟩)
    exact ⟨v, heq ▸ hyu, hzv⟩
  by_cases he : i = j
  · subst j
    have heq : y = z := EntranceState.ext (hy.trans hz.symm)
      (elementary_transform_unique N i x.paths y.paths z.paths hiy hjz)
    exact ⟨z, heq ▸ Relation.ReflTransGen.refl, .refl⟩
  · by_cases ha : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · obtain ⟨hai, haj, hd⟩ := entrance_adjacent_words N x.labels i j ha hi hj
      obtain ⟨F, hF, hFn⟩ := x.gap i hi
      obtain ⟨G, hG, hGn⟩ := x.gap j hj
      apply lift [j, i] [i, j] hai haj hd
      intro u v hu hv
      exact transform_steps_braid_unique N i j ha x.paths u v F G hF hG hFn hGn hu hv
    · have hn : i.1 ≠ j.1 := fun h => he (Fin.ext h)
      have hs : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by omega
      obtain ⟨hai, haj, hd⟩ := entrance_disjoint_words N x.labels i j hs hi hj
      apply lift [j] [i] hai haj hd
      intro u v hu hv
      exact transform_steps_unique N [j, i] x.paths u v
        ((transform_steps_commute N i j hs x.paths u).mp hu) hv

/-- Termination and the local braid diamonds imply confluence of admissible
words in the reduced-word argument preceding O'Connell `sym`. -/
theorem entranceStep_join {N : ℕ} (x y z : EntranceState N)
    (hxy : Relation.ReflTransGen EntranceStep x y)
    (hxz : Relation.ReflTransGen EntranceStep x z) :
    Relation.Join (Relation.ReflTransGen EntranceStep) y z := by
  let μ : EntranceState N → ℕ := fun u => ∑ k : Fin (N + 1), k.1 * (u.labels k).1
  have H (n : ℕ) : ∀ u : EntranceState N, μ u = n → ∀ v w : EntranceState N,
      Relation.ReflTransGen EntranceStep u v → Relation.ReflTransGen EntranceStep u w →
        Relation.Join (Relation.ReflTransGen EntranceStep) v w := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hn v w huv huw
      rcases huv.cases_head with rfl | ⟨a, hua, hav⟩
      · exact ⟨w, huw, .refl⟩
      rcases huw.cases_head with rfl | ⟨b, hub, hbw⟩
      · exact ⟨v, .refl, huv⟩
      obtain ⟨c, hac, hbc⟩ := entranceStep_local_join u a b hua hub
      have ha : μ a < n := hn ▸ entranceStep_decreases hua
      have hb : μ b < n := hn ▸ entranceStep_decreases hub
      obtain ⟨d, hvd, hcd⟩ := ih (μ a) ha a rfl v c hav hac
      obtain ⟨e, hwe, hde⟩ := ih (μ b) hb b rfl w d hbw (hbc.trans hcd)
      exact ⟨e, hvd.trans hde, hwe⟩
  exact H (μ x) x rfl y z hxy hxz

/-- Terminal normalized paths are unique in the reduced-word argument
preceding O'Connell `sym`; this is reduced-word independence for the longest word. -/
theorem entranceStep_terminal_unique {N : ℕ} (x y z : EntranceState N)
    (hxy : Relation.ReflTransGen EntranceStep x y)
    (hxz : Relation.ReflTransGen EntranceStep x z)
    (hy : ∀ u, ¬EntranceStep y u) (hz : ∀ u, ¬EntranceStep z u) : y = z := by
  obtain ⟨u, hyu, hzu⟩ := entranceStep_join x y z hxy hxz
  have hye : u = y := (Relation.reflTransGen_iff_eq hy).mp hyu
  have hze : u = z := (Relation.reflTransGen_iff_eq hz).mp hzu
  exact hye.symm.trans hze

end PathLaws.Polymer.OCY

end
