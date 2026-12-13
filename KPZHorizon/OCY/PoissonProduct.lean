module

public import KPZHorizon.Frozen.OCY.PoissonProduct.PoissonSqProduct
public import KPZHorizon.Frozen.OCY.PoissonProduct.PoissonG
public import PathLaws.Frozen.KH.PoissonSimplex.SimplexMeasure
public import Mathlib.MeasureTheory.Integral.Pi
public import PathLaws.Integration.DirichletSimplex
public import PathLaws.Poisson.SquaredProduct

@[expose] public section

open MeasureTheory

namespace KPZHorizon

/-- H `lem:q2prod`: with no interior points the product has one factor. -/
theorem poisson_sq_product_zero_order_impl (n m : ℤ) (_hmn : m ≤ n)
    (y x : ℝ) (_hxy : x < y) (nv : levelSimplex 0 m n)
    (yv : PathLaws.Simplex.orderedSimplex 0 x y) :
    poissonSqProduct 0 m n x y nv yv = PathLaws.Poisson.q (n - m) (y - x) ^ 2 := by
  simp [poissonSqProduct, PathLaws.Simplex.gap, PathLaws.Simplex.withEndpoints,
    Fin.snoc]

/-- H `eq:Dir_int`: equal endpoints leave the strict simplex empty. -/
theorem poisson_g_integral_zero_length_impl (k : ℕ) (n m : ℤ) (_hmn : m ≤ n)
    (x : ℝ) (nv : levelSimplex k m n) :
    Integrable (poissonG k m n x x nv) (PathLaws.Simplex.simplexMeasure k x x) ∧
      (∫ yv, poissonG k m n x x nv yv ∂PathLaws.Simplex.simplexMeasure k x x) = 0 := by
  have hempty : IsEmpty (PathLaws.Simplex.orderedSimplex k x x) := by
    refine ⟨fun v => ?_⟩
    have hend := v.property (show (0 : Fin (k + 2)) < Fin.last (k + 1) from
      Nat.zero_lt_succ k)
    simp [PathLaws.Simplex.withEndpoints] at hend
  have hz : (poissonG k m n x x nv) = 0 := funext (fun v => isEmptyElim v)
  rw [hz]
  exact ⟨integrable_zero _ _ _, integral_zero _ _⟩

private theorem sum_adjacent {R : Type*} [CommRing R] (k : ℕ)
    (f : Fin (k + 2) → R) :
    ∑ i : Fin (k + 1), (f i.succ - f i.castSucc) = f (Fin.last (k + 1)) - f 0 := by
  have h₁ := Fin.sum_univ_succ f
  have h₂ := Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]
  linear_combination h₂ - h₁

private theorem sum_levelGap (k : ℕ) (m n : ℤ) (_hmn : m ≤ n)
    (nv : levelSimplex k m n) :
    ∑ i : Fin (k + 1), levelGap k m n nv i = (n - m).toNat := by
  have hg (i : Fin (k + 1)) :
      0 ≤ PathLaws.Simplex.withEndpoints k m n nv.val i.succ -
        PathLaws.Simplex.withEndpoints k m n nv.val i.castSucc :=
    sub_nonneg.mpr (nv.property i.castSucc_le_succ)
  have h := sum_adjacent k (PathLaws.Simplex.withEndpoints k m n nv.val)
  have hc : (∑ i : Fin (k + 1), (levelGap k m n nv i : ℤ)) = n - m := by
    simp only [levelGap]
    simp_rw [Int.toNat_of_nonneg (hg _)]
    simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_zero, Fin.cons_last, Fin.snoc_last] using h
  have hn : ((n - m).toNat : ℤ) = n - m := Int.toNat_of_nonneg (sub_nonneg.mpr _hmn)
  exact_mod_cast hc.trans hn.symm

/-- H `eq:Dir_int`: integrate the monomial gap weight with even exponents. -/
theorem poisson_g_monomial_integral (k : ℕ) (n m : ℤ) (hmn : m ≤ n)
    (y x : ℝ) (hxy : x < y) (nv : levelSimplex k m n) :
    Integrable (poissonG k m n x y nv) (PathLaws.Simplex.simplexMeasure k x y) ∧
      (∫ yv, poissonG k m n x y nv yv ∂PathLaws.Simplex.simplexMeasure k x y) =
        Real.exp (-2 * (y - x)) * (2 : ℝ) ^ (2 * (n - m).toNat) *
          (y - x) ^ (2 * (n - m).toNat + k) /
          (Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) *
            ((2 * (n - m).toNat + k).factorial : ℝ)) *
          ∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k m n nv i) 1 : ℕ) := by
  -- Apply Dirichlet integration with twice each level gap.
  let p : Fin (k + 1) → ℕ := fun i => 2 * levelGap k m n nv i
  let A := Real.exp (-2 * (y - x)) * (2 : ℝ) ^ (2 * (n - m).toNat) /
    Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2)
  let B := ∏ i : Fin (k + 1),
    1 / (((p i).factorial : ℝ) * Real.sqrt (max (levelGap k m n nv i) 1 : ℕ))
  have he : poissonG k m n x y nv =
      fun v => (A * B) * PathLaws.Simplex.monomialWeight k x y p v := by
    funext v
    simp only [poissonG, PathLaws.Simplex.monomialWeight, div_eq_mul_inv,
      mul_inv_rev, Finset.prod_mul_distrib, one_mul, p, A, B, mul_comm, mul_left_comm, mul_assoc]
  have hs : ∑ i, p i = 2 * (n - m).toNat := by
    simp only [p, ← Finset.mul_sum, sum_levelGap k m n hmn nv]
  obtain ⟨hi, hv⟩ := PathLaws.Simplex.monomial_integral_impl k x y hxy p
  rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hv, hs]
  -- Cancel the factorials contributed by the Dirichlet numerator.
  have hB : B * (∏ i : Fin (k + 1), ((p i).factorial : ℝ)) =
      ∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k m n nv i) 1 : ℕ) := by
    dsimp only [B]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hf : ((p i).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  dsimp only [A]
  calc
    _ = (Real.exp (-2 * (y - x)) * (2 : ℝ) ^ (2 * (n - m).toNat) *
          (y - x) ^ (2 * (n - m).toNat + k) /
          (Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) *
            ((2 * (n - m).toNat + k).factorial : ℝ))) *
          (B * ∏ i : Fin (k + 1), ((p i).factorial : ℝ)) := by push_cast; ring
    _ = _ := by rw [hB]

/-- H `lem:q2prod`: Stirling comparison for the product of squared masses. -/
theorem poisson_sq_product_bound_impl :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      ∀ n m : ℤ, m ≤ n → ∀ y x : ℝ, x < y →
        ∀ nv : levelSimplex k m n, ∀ yv : PathLaws.Simplex.orderedSimplex k x y,
          poissonSqProduct k m n x y nv yv ≤ C ^ k * poissonG k m n x y nv yv := by
  obtain ⟨C₀, hC₀, hfact⟩ := PathLaws.Poisson.inv_factorial_sq_le_impl
  let D := max C₀ 1
  have hD : 1 ≤ D := le_max_right _ _
  have hDp : 0 < D := lt_of_lt_of_le zero_lt_one hD
  refine ⟨D ^ 2, sq_pos_of_pos hDp, fun k hk n m hmn y x hxy nv yv => ?_⟩
  let a := levelGap k m n nv
  let b := PathLaws.Simplex.gap k x y yv
  have ha (i : Fin (k + 1)) :
      0 ≤ PathLaws.Simplex.withEndpoints k m n nv.val i.succ -
        PathLaws.Simplex.withEndpoints k m n nv.val i.castSucc :=
    sub_nonneg.mpr (nv.property i.castSucc_le_succ)
  have hb (i : Fin (k + 1)) : 0 < b i :=
    sub_pos.mpr (yv.property i.castSucc_lt_succ)
  have hsum_b : ∑ i, b i = y - x := by
    simpa only [b, PathLaws.Simplex.gap, PathLaws.Simplex.withEndpoints,
      Fin.cons_last, Fin.snoc_last, Fin.cons_zero] using
      sum_adjacent k (PathLaws.Simplex.withEndpoints k x y yv.val)
  have hsum_a : ∑ i, 2 * a i = 2 * (n - m).toNat := by
    simp only [a, ← Finset.mul_sum, sum_levelGap k m n hmn nv]
  have hq : poissonSqProduct k m n x y nv yv =
      Real.exp (-2 * (y - x)) *
        ∏ i : Fin (k + 1), b i ^ (2 * a i) / ((a i).factorial : ℝ) ^ 2 := by
    have hi (i : Fin (k + 1)) :
        PathLaws.Poisson.q
          (PathLaws.Simplex.withEndpoints k m n nv.val i.succ -
            PathLaws.Simplex.withEndpoints k m n nv.val i.castSucc) (b i) ^ 2 =
        Real.exp (-2 * b i) * (b i ^ (2 * a i) / ((a i).factorial : ℝ) ^ 2) := by
      rw [PathLaws.Poisson.q_formula _ _ (ha i) (hb i).le]
      change (Real.exp (-b i) * b i ^ a i / ((a i).factorial : ℝ)) ^ 2 = _
      rw [div_pow, mul_pow, ← Real.exp_nat_mul, ← pow_mul, Nat.mul_comm (a i) 2]
      norm_num only [Nat.cast_ofNat]
      rw [show (2 : ℝ) * -b i = -2 * b i by ring]
      ring
    change (∏ i : Fin (k + 1), PathLaws.Poisson.q _ (b i) ^ 2) = _
    simp_rw [hi]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 2
    rw [← Finset.mul_sum, hsum_b]
  -- Apply the factorial comparison to each nonnegative gap power.
  have hlocal (i : Fin (k + 1)) :
      b i ^ (2 * a i) / ((a i).factorial : ℝ) ^ 2 ≤
        (D / Real.sqrt Real.pi) * (2 : ℝ) ^ (2 * a i) *
          (b i ^ (2 * a i) /
            (((2 * a i).factorial : ℝ) * Real.sqrt (max (a i) 1 : ℕ))) := by
    have h := mul_le_mul_of_nonneg_left (hfact (a i))
      (pow_nonneg (hb i).le (2 * a i))
    have hs : Real.sqrt (Real.pi * (max (a i) 1 : ℕ)) =
        Real.sqrt Real.pi * Real.sqrt (max (a i) 1 : ℕ) :=
      Real.sqrt_mul Real.pi_pos.le _
    rw [hs] at h
    calc
      _ ≤ b i ^ (2 * a i) * (C₀ * (2 : ℝ) ^ (2 * a i) /
          (((2 * a i).factorial : ℝ) *
            (Real.sqrt Real.pi * Real.sqrt (max (a i) 1 : ℕ)))) := by
        simpa only [div_eq_mul_inv, one_mul] using h
      _ ≤ b i ^ (2 * a i) * (D * (2 : ℝ) ^ (2 * a i) /
          (((2 * a i).factorial : ℝ) *
            (Real.sqrt Real.pi * Real.sqrt (max (a i) 1 : ℕ)))) := by
        gcongr
        · exact pow_nonneg (hb i).le _
        · exact le_max_left _ _
      _ = _ := by ring
  have hprod := Finset.prod_le_prod₀
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin (k + 1)))) =>
      div_nonneg (pow_nonneg (hb i).le _) (sq_nonneg _))
    (fun i _ => hlocal i)
  have hp : Real.sqrt Real.pi ^ (k + 1) = Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  have he : (∏ i : Fin (k + 1),
        (D / Real.sqrt Real.pi) * (2 : ℝ) ^ (2 * a i) *
          (b i ^ (2 * a i) /
            (((2 * a i).factorial : ℝ) * Real.sqrt (max (a i) 1 : ℕ)))) =
      D ^ (k + 1) / Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) *
        (2 : ℝ) ^ (2 * (n - m).toNat) *
        ∏ i : Fin (k + 1), b i ^ (2 * a i) /
          (((2 * a i).factorial : ℝ) * Real.sqrt (max (a i) 1 : ℕ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, hsum_a, div_pow, hp]
  have hg : 0 ≤ poissonG k m n x y nv yv := by
    dsimp only [poissonG]
    apply mul_nonneg (by positivity)
    apply Finset.prod_nonneg
    intro i _
    exact div_nonneg (pow_nonneg (hb i).le _) (by positivity)
  calc
    _ ≤ Real.exp (-2 * (y - x)) *
        (∏ i : Fin (k + 1), (D / Real.sqrt Real.pi) * (2 : ℝ) ^ (2 * a i) *
          (b i ^ (2 * a i) /
            (((2 * a i).factorial : ℝ) * Real.sqrt (max (a i) 1 : ℕ)))) := by
      rw [hq]
      exact mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = D ^ (k + 1) * poissonG k m n x y nv yv := by
      rw [he]
      dsimp only [poissonG, a, b]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hg
      rw [← pow_mul]
      exact pow_le_pow_right₀ hD (by omega : k + 1 ≤ 2 * k)

/-- H `eq:Dir_int`: the comparison kernel mass from Dirichlet integration. -/
theorem poisson_g_integral_impl (k : ℕ) (_hk : 0 < k) (n m : ℤ) (hmn : m ≤ n)
    (y x : ℝ) (hxy : x < y) (nv : levelSimplex k m n) :
    Integrable (poissonG k m n x y nv) (PathLaws.Simplex.simplexMeasure k x y) ∧
      (∫ yv, poissonG k m n x y nv yv ∂PathLaws.Simplex.simplexMeasure k x y) =
        (2 : ℝ) ^ (2 * (n - m).toNat) * ((n - m).toNat.factorial : ℝ) ^ 2 *
            (y - x) ^ k * PathLaws.Poisson.q (n - m) (y - x) ^ 2 /
          (Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) *
            ((2 * (n - m).toNat + k).factorial : ℝ)) *
          ∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k m n nv i) 1 : ℕ) :=
by
  -- Restore the Poisson mass in the explicit Dirichlet expression.
  obtain ⟨hi, hv⟩ := poisson_g_monomial_integral k n m hmn y x hxy nv
  refine ⟨hi, hv.trans ?_⟩
  rw [PathLaws.Poisson.q_formula (n - m) (y - x) (sub_nonneg.mpr hmn) (sub_pos.mpr hxy).le]
  have hf : ((n - m).toNat.factorial : ℝ) ≠ 0 := by positivity
  have he : Real.exp (-2 * (y - x)) = Real.exp (-(y - x)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [he, pow_add, pow_mul]
  field_simp
  ring


/-- H `eq:Dir_int`: the comparison kernel mass from Dirichlet integration. -/
theorem poisson_g_integral_zero_order_impl (n m : ℤ) (hmn : m ≤ n)
    (y x : ℝ) (hxy : x < y) (nv : levelSimplex 0 m n) :
    Integrable (poissonG 0 m n x y nv) (PathLaws.Simplex.simplexMeasure 0 x y) ∧
      (∫ yv, poissonG 0 m n x y nv yv ∂PathLaws.Simplex.simplexMeasure 0 x y) =
        Real.exp (-2 * (y - x)) * (2 : ℝ) ^ (2 * (n - m).toNat) *
            (y - x) ^ (2 * (n - m).toNat) /
          (Real.sqrt Real.pi * ((2 * (n - m).toNat).factorial : ℝ) *
            Real.sqrt (max (n - m).toNat 1 : ℕ)) :=
by
  -- The empty tuple leaves exactly one endpoint gap.
  obtain ⟨hi, hv⟩ := poisson_g_monomial_integral 0 n m hmn y x hxy nv
  refine ⟨hi, hv.trans ?_⟩
  have hg : levelGap 0 m n nv (0 : Fin 1) = (n - m).toNat := by
    change (Fin.snoc (α := fun _ => ℤ) nv.val n (Fin.last 0) - m).toNat = _
    rw [Fin.snoc_last]
  have hp : Real.pi ^ (((0 + 1 : ℕ) : ℝ) / 2) = Real.sqrt Real.pi := by
    norm_num [Real.sqrt_eq_rpow]
  rw [hp]
  have hprod : (∏ i : Fin (0 + 1), 1 / Real.sqrt (max (levelGap 0 m n nv i) 1 : ℕ)) =
      1 / Real.sqrt (max (n - m).toNat 1 : ℕ) := by
    calc
      _ = 1 / Real.sqrt (max (levelGap 0 m n nv 0) 1 : ℕ) :=
        Fin.prod_univ_one (fun i : Fin 1 => 1 / Real.sqrt (max (levelGap 0 m n nv i) 1 : ℕ))
      _ = _ := by rw [hg]
  rw [hprod]
  simp only [Nat.add_zero]
  ring


end KPZHorizon

end
