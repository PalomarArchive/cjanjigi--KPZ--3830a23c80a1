module

public import PathLaws.Queues.Scaling
public import PathLaws.Queues.IntertwiningAux

@[expose] public section

/-! # Deterministic finite-temperature queue intertwining

Source: H, lem:intertwine (fullid), Iyp, intfin, and lem:extint.
The analytic definitions and temperature-one proof are in IntertwiningAux.
The shared unitTemperature is imported from Scaling with its identical approved body.
KH-E20 corrects the residual arguments; KH-E21 corrects the differential
and supplies the lower-boundary estimate.
-/

open MeasureTheory Filter Topology

namespace PathLaws.Queues

/-- H, Lemma 2.7 `lem:intertwine`, `fullid`: the two departures, coupled through
the residual, give the right-nested three-input departure.
The graph hypotheses express exactly that all displayed operations are defined;
in particular the recursive right-hand side includes its inner `(Y¹,Y²)` queue. -/
-- ERRATUM KH-E20: the residual is B² = R_β(B¹,Y¹).
theorem d_intertwining_provider (β : PositiveTemperature) (Y₂ Y₁ B₁ B₂ D₁ D₂ lhs rhs : PinnedPath)
    (hB₂ : is_r β B₁ Y₁ B₂) (hD₁ : is_d β B₁ Y₁ D₁)
    (hD₂ : is_d β B₂ Y₂ D₂) (hlhs : is_d β D₁ D₂ lhs)
    (hrhs : is_d_iterate β 2 (Fin.cons B₁ (Fin.cons Y₁ (fun _ : Fin 1 => Y₂))) rhs) :
    lhs = rhs := by
  -- H, Lemma 2.6 reduces every displayed operation to temperature one.
  let γ : PositiveTemperature := ⟨β.1⁻¹, inv_pos.mpr β.2⟩
  let T := tTransformPinned γ 0
  have htemp : temperatureProduct β γ = unitTemperature :=
    Subtype.ext (mul_inv_cancel₀ β.2.ne')
  have hR := is_r_tTransform_provider β γ 0 B₁ Y₁ B₂ hB₂
  have h₁ := is_d_tTransform_provider β γ 0 B₁ Y₁ D₁ hD₁
  have h₂ := is_d_tTransform_provider β γ 0 B₂ Y₂ D₂ hD₂
  have hL := is_d_tTransform_provider β γ 0 D₁ D₂ lhs hlhs
  have hN := is_d_iterate_tTransform_provider β γ 0 2 _ rhs hrhs
  rw [htemp] at hR h₁ h₂ hL hN
  have hvec : tTransformPaths γ 0 (Fin.cons B₁ (Fin.cons Y₁ (fun _ : Fin 1 => Y₂))) =
      Fin.cons (T B₁) (Fin.cons (T Y₁) (fun _ : Fin 1 => T Y₂)) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun _ => rfl) j
  rw [hvec] at hN
  have heq := d_intertwining_unit (T Y₂) (T Y₁) (T B₁) (T B₂)
    (T D₁) (T D₂) (T lhs) (T rhs) hR h₁ h₂ hL hN
  -- Positive dilation is injective on continuous pinned paths.
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  have hx := congrArg (fun f : PinnedPath => f (x / γ.1 ^ 2)) heq
  change γ.1⁻¹ * lhs (γ.1 ^ 2 * (x / γ.1 ^ 2)) + 0 * _ =
    γ.1⁻¹ * rhs (γ.1 ^ 2 * (x / γ.1 ^ 2)) + 0 * _ at hx
  simp only [mul_div_cancel₀ _ (pow_ne_zero 2 γ.2.ne'), zero_mul, add_zero] at hx
  exact mul_left_cancel₀ (inv_ne_zero γ.2.ne') hx

/-- H, `hat D iterated`: identifying equal tuple lengths preserves the recursive graph. -/
theorem is_d_iterate_cast_iff (β : PositiveTemperature) {m n : ℕ} (h : m = n)
    (Y : Fin (n + 1) → PinnedPath) (η : PinnedPath) :
    is_d_iterate β m (Y ∘ Fin.cast (congrArg (fun k => k + 1) h)) η ↔
      is_d_iterate β n Y η := by
  subst n
  rfl

/-- H, `hat D iterated`: a two-input iterate is exactly a single guarded departure. -/
theorem is_d_iterate_one_iff (β : PositiveTemperature) (B Y D : PinnedPath) :
    is_d_iterate β 1 (Fin.cons B (fun _ : Fin 1 => Y)) D ↔ is_d β B Y D := by
  constructor
  · rintro ⟨Z, hZ, hd⟩
    have heq : Z = Y := hZ
    subst Z
    exact hd
  · intro hd
    exact ⟨Y, rfl, hd⟩

/-- H, `lem:extint`: removing the first coordinate preserves the residual-chain recursion. -/
theorem is_residual_chain_tail (β : PositiveTemperature) {n : ℕ}
    (B Y : Fin (n + 1) → PinnedPath) (hB : is_residual_chain β B Y) :
    is_residual_chain β (fun i : Fin n => B i.succ) (fun i => Y i.succ) := by
  intro i j hij
  exact hB i.succ j.succ (by simp only [Fin.val_succ]; omega)

/-- H, `lem:extint`: the departure prefix followed by the tail unfolds at its first entry. -/
theorem is_d_iterate_snoc_iff (β : PositiveTemperature) (k : ℕ)
    (D : Fin (k + 1) → PinnedPath) (tail rhs : PinnedPath) :
    is_d_iterate β (k + 1) (Fin.snoc (α := fun _ => PinnedPath) D tail) rhs ↔
      ∃ Z : PinnedPath,
        is_d_iterate β k (Fin.snoc (α := fun _ => PinnedPath) (fun i => D i.succ) tail) Z ∧
          is_d β (D 0) Z rhs := by
  have hfirst : Fin.snoc (α := fun _ => PinnedPath) D tail (0 : Fin (k + 2)) = D 0 :=
    Fin.snoc_apply_zero (n := k + 1) (α := fun _ => PinnedPath) tail D
  have htail : (fun i => Fin.snoc (α := fun _ => PinnedPath) D tail i.succ) =
      Fin.snoc (α := fun _ => PinnedPath) (fun i => D i.succ) tail := by
    funext i
    exact Fin.lastCases (by simp only [Fin.snoc_last, Fin.succ_last])
      (fun j => by simp only [Fin.snoc_castSucc, Fin.succ_castSucc]) i
  change (∃ Z, is_d_iterate β k (fun i => Fin.snoc (α := fun _ => PinnedPath) D tail i.succ) Z ∧
    is_d β (Fin.snoc (α := fun _ => PinnedPath) D tail 0) Z rhs) ↔ _
  rw [hfirst, htail]

/-- H, `lem:extint`: the first-split step for any remaining tail.
Uniqueness identifies the common inner iterate before applying `fullid`. -/
theorem d_iterate_first_intertwining (β : PositiveTemperature) (n : ℕ)
    (B₁ B₂ D₁ : PinnedPath) (Y : Fin (n + 2) → PinnedPath)
    (hB₂ : is_r β B₁ (Y 0) B₂)
    (hD₁ : is_d β B₁ (Y 0) D₁)
    (tail lhs rhs : PinnedPath)
    (htail : is_d_iterate β (n + 1)
      (Fin.cons B₂ (fun i => Y i.succ)) tail)
    (hlhs : is_d_iterate β (n + 2) (Fin.cons B₁ Y) lhs)
    (hrhs : is_d β D₁ tail rhs) : lhs = rhs := by
  -- Both nests contain the same iterate of Y²,...,Yⁿ.
  obtain ⟨Z, hZ, htail⟩ := htail
  obtain ⟨Z₁, hZ₁, hlhs⟩ := hlhs
  obtain ⟨Z', hZ', hZ₁⟩ := hZ₁
  have heq : Z' = Z := is_d_iterate_unique β n
    (fun i => Y i.succ) Z' Z hZ' hZ
  subst Z'
  -- The source's first-split calculation is precisely the three-input identity.
  exact (d_intertwining_provider β Z (Y 0) B₁ B₂ D₁ tail rhs lhs hB₂ hD₁ htail hrhs
    ⟨Z₁, ⟨Z, rfl, hZ₁⟩, hlhs⟩).symm

/-- H, Lemma A.3 `lem:extint`: for every split `1 ≤ k ≤ n-1`, the first `k`
departures followed by the residual-tail iterate have the original output.
`B`, `Y`, and the departure prefix use source coordinates minus one; `k.1`
is the source split parameter. Every residual, departure, tail and outer iterate
has its own guarded graph. No unused departures after the split are assumed. -/
theorem d_iterate_extended_intertwining_provider (n : ℕ) (hn : 2 ≤ n)
    (B Y : Fin n → PinnedPath) (β : PositiveTemperature) (hB : is_residual_chain β B Y)
    (k : Fin n) (hk : 1 ≤ k.1) (D : Fin k.1 → PinnedPath)
    (hD : ∀ i : Fin k.1,
      is_d β (B (Fin.castLE (Nat.le_of_lt k.2) i))
        (Y (Fin.castLE (Nat.le_of_lt k.2) i)) (D i))
    (tail lhs rhs : PinnedPath)
    (htail : is_d_iterate β (n - k.1) (Fin.cons (B k) (pathTail Y k)) tail)
    (hlhs : is_d_iterate β n
      (Fin.cons (B ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩) Y) lhs)
    (hrhs : is_d_iterate β k.1 (Fin.snoc D tail) rhs) :
    lhs = rhs := by
  induction n using Nat.strong_induction_on generalizing tail lhs rhs with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        rcases k with ⟨k, hkn⟩
        cases k with
        | zero => change 1 ≤ 0 at hk; omega
        | succ k =>
          cases k with
          | zero =>
            -- A.3, k = 1: identify the residual tail and apply the first-split calculation.
            have hlen : n + 1 + 1 - (0 + 1) = n + 1 := by omega
            have hvec : Fin.cons (B ⟨1, hkn⟩) (pathTail Y ⟨1, hkn⟩) =
                (Fin.cons (B 1) (fun i : Fin (n + 1) => Y i.succ)) ∘
                  Fin.cast (congrArg (fun m => m + 1) hlen) := by
              funext i
              refine Fin.cases rfl (fun j => ?_) i
              change Y ⟨1 + j.1, _⟩ = Y ⟨j.1 + 1, _⟩
              apply congrArg Y
              apply Fin.ext
              change 1 + j.1 = j.1 + 1
              omega
            have hResidualTail : is_d_iterate β (n + 1)
                (Fin.cons (B 1) (fun i => Y i.succ)) tail := by
              rw [hvec] at htail
              exact (is_d_iterate_cast_iff β hlen _ tail).mp htail
            obtain ⟨Z, hZ, hd⟩ := hrhs
            have hZe : Z = tail := hZ
            subst Z
            have hfirst : Fin.snoc (α := fun _ => PinnedPath) D tail
                (0 : Fin 2) = D 0 := Fin.snoc_apply_zero (n := 1) (α := fun _ => PinnedPath) tail D
            rw [hfirst] at hd
            exact d_iterate_first_intertwining β n (B 0) (B 1) (D 0) Y
              (hB 0 1 rfl) (hD 0) tail lhs rhs hResidualTail hlhs hd
          | succ k =>
            -- A.3, k ≥ 2: shift the residual chain and departure prefix by one.
            have hn' : 2 ≤ n + 1 := by omega
            let B' : Fin (n + 1) → PinnedPath := fun i => B i.succ
            let Y' : Fin (n + 1) → PinnedPath := fun i => Y i.succ
            let k' : Fin (n + 1) := ⟨k + 1, by omega⟩
            let D' : Fin (k + 1) → PinnedPath := fun i => D i.succ
            -- The original graph supplies the intermediate residual tail and its guards.
            obtain ⟨M, hM⟩ := exists_residual_tail_iterate β n (B 0) (B 1) Y
              (hB 0 1 rfl) lhs hlhs
            obtain ⟨R, hR, hd⟩ := (is_d_iterate_snoc_iff β (k + 1) D tail rhs).mp hrhs
            have hD' : ∀ i : Fin (k + 1),
                is_d β (B' (Fin.castLE (Nat.le_of_lt k'.2) i))
                  (Y' (Fin.castLE (Nat.le_of_lt k'.2) i)) (D' i) := by
              intro i
              exact hD i.succ
            have hResidualTail : is_d_iterate β ((n + 1) - k'.1)
                (Fin.cons (B' k') (pathTail Y' k')) tail := by
              have hlen : (n + 1) - k'.1 = (n + 1 + 1) - (k + 1 + 1) := by
                dsimp [k']; omega
              have hvec : Fin.cons (B' k') (pathTail Y' k') =
                  (Fin.cons (B ⟨k + 1 + 1, hkn⟩)
                    (pathTail Y ⟨k + 1 + 1, hkn⟩)) ∘ Fin.cast (congrArg (fun m => m + 1) hlen) := by
                funext i
                refine Fin.cases ?_ (fun j => ?_) i
                · rfl
                · dsimp [pathTail, Y', k']
                  apply congrArg Y
                  apply Fin.ext
                  dsimp
                  omega
              rw [hvec]
              exact (is_d_iterate_cast_iff β hlen _ tail).mpr htail
            -- Apply induction to the shifted tail, then finish with the k = 1 calculation.
            have hResidualTailEq : M = R := ih (n + 1) (by omega) hn' B' Y'
              (is_residual_chain_tail β B Y hB) k' (by dsimp [k']; omega) D' hD'
              tail M R hResidualTail hM hR
            subst R
            exact d_iterate_first_intertwining β n (B 0) (B 1) (D 0) Y
              (hB 0 1 rfl) (hD 0) M lhs rhs hM hlhs hd


/-- H, `intertwining`: the `n+1`-input departure equals the `n`-input iterate of
all `n` individual departures along the residual chain, for `n ≥ 2`.
The cast in the right-hand input only identifies `(n-1)+1` with `n`.
All operations, including inner iterates, carry their approved guards. -/
theorem d_iterate_intertwining_provider (n : ℕ) (hn : 2 ≤ n)
    (B Y D : Fin n → PinnedPath) (β : PositiveTemperature) (hB : is_residual_chain β B Y)
    (hD : ∀ i : Fin n, is_d β (B i) (Y i) (D i)) (lhs rhs : PinnedPath)
    (hlhs : is_d_iterate β n
      (Fin.cons (B ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩) Y) lhs)
    (hrhs : is_d_iterate β (n - 1)
      (D ∘ Fin.cast (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hn))) rhs) :
    lhs = rhs := by
  let k : Fin n := ⟨n - 1, by omega⟩
  let P : Fin (n - 1) → PinnedPath := fun i => D (Fin.castLE (by omega) i)
  have hP : ∀ i : Fin k.1,
      is_d β (B (Fin.castLE (Nat.le_of_lt k.2) i))
        (Y (Fin.castLE (Nat.le_of_lt k.2) i)) (P i) := fun i => hD _
  -- At the last split the residual tail is the final individual departure.
  have hlen : n - k.1 = 1 := by dsimp [k]; omega
  have hvec : Fin.cons (B k) (pathTail Y k) =
      (Fin.cons (B k) (fun _ : Fin 1 => Y k)) ∘
        Fin.cast (congrArg (fun m => m + 1) hlen) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change Y ⟨k.1 + j.1, _⟩ = Y k
      apply congrArg Y
      apply Fin.ext
      have hj : j.1 = 0 := by have := j.2; dsimp [k] at *; omega
      simp only [hj, Nat.add_zero]
  have ht : is_d_iterate β (n - k.1) (Fin.cons (B k) (pathTail Y k)) (D k) := by
    rw [hvec]
    apply (is_d_iterate_cast_iff β hlen _ (D k)).mpr
    exact (is_d_iterate_one_iff β (B k) (Y k) (D k)).mpr (hD k)
  -- The prefix and last departure are exactly the original tuple, up to its approved cast.
  have hsnoc : Fin.snoc (α := fun _ => PinnedPath) P (D k) =
      D ∘ Fin.cast (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hn)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      apply congrArg D
      apply Fin.ext
      rfl
    · rw [Fin.snoc_castSucc]
      apply congrArg D
      apply Fin.ext
      rfl
  have hr : is_d_iterate β k.1 (Fin.snoc P (D k)) rhs := by
    rw [hsnoc]
    exact hrhs
  exact d_iterate_extended_intertwining_provider n hn B Y β hB k
    (by dsimp [k]; omega) P hP (D k) lhs rhs ht hlhs hr


end PathLaws.Queues
