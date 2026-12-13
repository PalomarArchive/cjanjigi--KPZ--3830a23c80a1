module

public import KPZErgodicity.Main.Shape.GreenDampedSummable

@[expose] public section

namespace KPZErgodicity

-- The geometric comparison is summable on both halves of the integers.
private theorem exterior_geometric_summable :
    Summable (fun i : ℤ => Real.exp (-|(i : ℝ)|)) := by
  apply Summable.of_nat_of_neg
  · simpa using Real.summable_exp_neg_nat
  · simpa using Real.summable_exp_neg_nat

/-- A shift-uniform Gaussian sum, using the geometric summability argument of
`green_damped_gaussian_summable`. -/
theorem green_exterior_gaussian_sum_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      Summable (fun i : ℤ => Real.exp (-((i : ℝ) - x)^2 / 64)) ∧
      (∑' i : ℤ, Real.exp (-((i : ℝ) - x)^2 / 64)) ≤ C := by
  let g : ℤ → ℝ := fun i => Real.exp (65) * Real.exp (-|(i : ℝ)|)
  have hg : Summable g := exterior_geometric_summable.mul_left _
  refine ⟨(∑' i, g i) + 1, ?_, ?_⟩
  · have : 0 ≤ ∑' i, g i := tsum_nonneg (fun i => by dsimp [g]; positivity)
    linarith
  intro x
  let r : ℝ := x - (⌊x⌋ : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le x)
  have hr1 : r ≤ 1 := by change x - (⌊x⌋ : ℝ) ≤ 1; linarith [Int.lt_floor_add_one x]
  let f : ℤ → ℝ := fun i => Real.exp (-((i : ℝ) - r)^2 / 64)
  have hfg : ∀ i, f i ≤ g i := by
    intro i
    have ha : |(i : ℝ)| ≤ |(i : ℝ) - r| + 1 := by
      have h := abs_add_le ((i : ℝ) - r) r
      rw [sub_add_cancel, abs_of_nonneg hr0] at h
      linarith
    have hs := sq_nonneg (|(i : ℝ) - r| - 32)
    have he := sq_abs ((i : ℝ) - r)
    dsimp [f, g]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hf : Summable f := Summable.of_nonneg_of_le (fun i => by dsimp [f]; positivity) hfg hg
  -- Translate by the floor; the residual shift lies in the unit interval.
  let e : ℤ ≃ ℤ := Equiv.addRight ⌊x⌋
  have hshift (i : ℤ) : Real.exp (-(((e i : ℤ) : ℝ) - x)^2 / 64) = f i := by
    change Real.exp (-(((i + ⌊x⌋ : ℤ) : ℝ) - x)^2 / 64) =
      Real.exp (-((i : ℝ) - (x - (⌊x⌋ : ℝ)))^2 / 64)
    push_cast
    congr 2; ring
  have hsum : Summable (fun i : ℤ => Real.exp (-((i : ℝ) - x)^2 / 64)) := by
    apply (e.summable_iff).mp
    convert hf using 1
    funext i
    exact hshift i
  refine ⟨hsum, ?_⟩
  have hle := Summable.tsum_le_tsum hfg hf hg
  have heq := e.tsum_eq (fun i : ℤ => Real.exp (-((i : ℝ) - x)^2 / 64))
  simp only [hshift] at heq
  linarith

/-- The product version of `green_exterior_gaussian_sum_uniform` is uniform
in both spatial shifts. -/
theorem green_exterior_gaussian_product_sum_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ,
      Summable (fun ij : ℤ × ℤ =>
        Real.exp (-(((ij.1 : ℝ)-x)^2 + ((ij.2 : ℝ)-y)^2) / 64)) ∧
      (∑' ij : ℤ × ℤ,
        Real.exp (-(((ij.1 : ℝ)-x)^2 + ((ij.2 : ℝ)-y)^2) / 64)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := green_exterior_gaussian_sum_uniform
  refine ⟨C*C, mul_pos hC hC, fun x y => ?_⟩
  obtain ⟨hx, hxC⟩ := hbound x
  obtain ⟨hy, hyC⟩ := hbound y
  let f : ℤ → ℝ := fun i => Real.exp (-((i : ℝ)-x)^2 / 64)
  let g : ℤ → ℝ := fun j => Real.exp (-((j : ℝ)-y)^2 / 64)
  have hprod : Summable (fun ij : ℤ × ℤ => f ij.1 * g ij.2) :=
    hx.mul_of_nonneg hy (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have heq (ij : ℤ × ℤ) :
      Real.exp (-(((ij.1 : ℝ)-x)^2 + ((ij.2 : ℝ)-y)^2) / 64) =
        f ij.1 * g ij.2 := by
    dsimp [f, g]
    rw [← Real.exp_add]
    congr 1
    ring
  -- Factor the two-dimensional sum and apply the one-dimensional bounds.
  refine ⟨?_, ?_⟩
  · convert hprod using 1
    funext ij
    exact heq ij
  · simp_rw [heq]
    rw [← hx.tsum_mul_tsum hy hprod]
    exact mul_le_mul hxC hyC (tsum_nonneg fun _ => Real.exp_nonneg _) hC.le


open MeasureTheory Set

-- Integration over a unit cell preserves a pointwise constant bound.
private theorem exterior_unit_integral_le (f : ℝ → ℝ) (i M : ℝ)
    (hf : IntegrableOn f (Icc i (i+1)))
    (hbound : ∀ u ∈ Icc i (i+1), f u ≤ M) :
    (∫ u in Icc i (i+1), f u) ≤ M := by
  have hfinite : volume (Icc i (i+1)) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have h := setIntegral_mono_on hf (integrableOn_const hfinite) measurableSet_Icc hbound
  have hm : volume.real (Icc i (i+1)) = 1 := by
    rw [measureReal_def, Real.volume_Icc]
    simp only [add_sub_cancel_left, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1)]
  rw [setIntegral_const, hm, one_smul] at h
  exact h

/-- The middle factors in `green_upper_damped_global_bound_ae` obey a joint
linear-envelope bound, using the unit-cell comparison in
`green_damped_series_summable_ae`. -/
theorem green_exterior_middle_factors_bound
    (E : ℝ → ℝ → ℝ) (K n i j : ℝ) (hK : 0 ≤ K)
    (hE : ∀ p q, |E p q| ≤ K * (n + |p| + |q| + 1))
    (hi : IntegrableOn (fun u => Real.exp (E u j)) (Icc i (i+1)))
    (hj : IntegrableOn (fun w => Real.exp (E (i+1) w)) (Icc j (j+1))) :
    Real.exp (-E (i+1) j) *
      (∫ u in Icc i (i+1), Real.exp (E u j)) *
      (∫ w in Icc j (j+1), Real.exp (E (i+1) w)) ≤
        Real.exp (3 * K * (n + |i| + |j| + 3)) := by
  -- Points in either unit cell differ from the lower corner by at most one.
  have hoff (z u : ℝ) (hu : u ∈ Icc z (z+1)) : |u| ≤ |z| + 1 := by
    have h : |u-z| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h' := abs_add_le (u-z) z
    rw [sub_add_cancel] at h'
    linarith
  have hc : |i+1| ≤ |i|+1 := by
    simpa only [abs_one] using abs_add_le i 1
  let A := K * (n + |i| + |j| + 3)
  have hcorner : -E (i+1) j ≤ A := by
    have h := (abs_le.mp (hE (i+1) j)).1
    have hh := mul_le_mul_of_nonneg_left (show n + |i+1| + |j| + 1 ≤
      n + |i| + |j| + 3 by linarith) hK
    dsimp [A]
    linarith
  have hs1 : (∫ u in Icc i (i+1), Real.exp (E u j)) ≤ Real.exp A := by
    apply exterior_unit_integral_le _ _ _ hi
    intro u hu
    apply Real.exp_le_exp.mpr
    have h := (abs_le.mp (hE u j)).2
    have hh := mul_le_mul_of_nonneg_left (show n + |u| + |j| + 1 ≤
      n + |i| + |j| + 3 by linarith [hoff i u hu]) hK
    dsimp [A]
    linarith
  have hs2 : (∫ w in Icc j (j+1), Real.exp (E (i+1) w)) ≤ Real.exp A := by
    apply exterior_unit_integral_le _ _ _ hj
    intro w hw
    apply Real.exp_le_exp.mpr
    have h := (abs_le.mp (hE (i+1) w)).2
    have hh := mul_le_mul_of_nonneg_left (show n + |i+1| + |w| + 1 ≤
      n + |i| + |j| + 3 by linarith [hoff j w hw]) hK
    dsimp [A]
    linarith
  -- Multiply the three nonnegative factors and combine their exponents.
  have hn1 : 0 ≤ ∫ u in Icc i (i+1), Real.exp (E u j) :=
    integral_nonneg fun _ => Real.exp_nonneg _
  have hn2 : 0 ≤ ∫ w in Icc j (j+1), Real.exp (E (i+1) w) :=
    integral_nonneg fun _ => Real.exp_nonneg _
  calc
    _ ≤ Real.exp A * Real.exp A * Real.exp A :=
      mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hcorner) hs1 hn1
        (Real.exp_nonneg _)) hs2 hn2 (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [A]
      ring

/-- Exterior cells have enough quadratic damping for the displacement loss.
This is the deterministic distance step in `green_upper_damped_global_bound_ae`. -/
theorem green_exterior_distance_bound (C n x y i j : ℝ)
    (hC : 0 ≤ C) (hn : 0 ≤ n) (hx : |x| ≤ C*n) (hy : |y| ≤ C*n)
    (hout : 8*(C+1)*n < max |i| |j|) :
    4*(y-x)^2 + 16*n^2 ≤ (i-x)^2 + (j-y)^2 := by
  -- The displacement of either endpoint is at most twice the box radius.
  have hcn : 0 ≤ C*n := mul_nonneg hC hn
  have hdelta : |y-x| ≤ 2*(C*n) := by
    have h := abs_add_le y (-x)
    rw [← sub_eq_add_neg, abs_neg] at h
    linarith
  have hdeltapos : 0 ≤ |y-x| := abs_nonneg _
  have hdelta2 : (y-x)^2 ≤ (2*(C*n))^2 := by
    have h := sq_le_sq₀ hdeltapos (by positivity : 0 ≤ 2*(C*n))
    have hh := h.mpr hdelta
    simpa only [sq_abs] using hh
  -- An exterior coordinate is at least seven box radii from its endpoint.
  have hlarge : 7*(C*n+n) ≤ |i-x| ∨ 7*(C*n+n) ≤ |j-y| := by
    rcases lt_max_iff.mp hout with hi | hj
    · left
      have h := abs_add_le (i-x) x
      rw [sub_add_cancel] at h
      nlinarith
    · right
      have h := abs_add_le (j-y) y
      rw [sub_add_cancel] at h
      nlinarith
  have hbase : 0 ≤ 7*(C*n+n) := by positivity
  have hq : (7*(C*n+n))^2 ≤ (i-x)^2 + (j-y)^2 := by
    rcases hlarge with hi | hj
    · have h := (sq_le_sq₀ hbase (abs_nonneg (i-x))).mpr hi
      rw [sq_abs] at h
      nlinarith [sq_nonneg (j-y)]
    · have h := (sq_le_sq₀ hbase (abs_nonneg (j-y))).mpr hj
      rw [sq_abs] at h
      nlinarith [sq_nonneg (i-x)]
  nlinarith [sq_nonneg (C*n-n)]

/-- The spatial linear envelope is absorbed by a fixed fraction of the
quadratic factor in `green_upper_damped_global_bound_ae`. -/
theorem green_exterior_linear_absorption (C K n x y i j : ℝ)
    (hK : 0 ≤ K)
    (hx : |x| ≤ C*n) (hy : |y| ≤ C*n) :
    3*K*(n+|i|+|j|+3) ≤
      ((i-x)^2+(j-y)^2)/32 + 3*K*(n+2*C*n+3) + 144*K^2 := by
  -- Move each endpoint to its cell coordinate by the triangle inequality.
  have hi : |i| ≤ |i-x| + C*n := by
    have h := abs_add_le (i-x) x
    rw [sub_add_cancel] at h
    linarith
  have hj : |j| ≤ |j-y| + C*n := by
    have h := abs_add_le (j-y) y
    rw [sub_add_cancel] at h
    linarith
  have hlin := mul_le_mul_of_nonneg_left
    (show n+|i|+|j|+3 ≤ n+|i-x|+|j-y|+2*C*n+3 by linarith)
    (show 0 ≤ 3*K by positivity)
  -- Complete a square for each shifted coordinate.
  have hs1 := sq_nonneg (|i-x|-48*K)
  have hs2 := sq_nonneg (|j-y|-48*K)
  have he1 := sq_abs (i-x)
  have he2 := sq_abs (j-y)
  nlinarith

/-- On exterior cells the Gaussian factor absorbs the linear envelope and
pays the sharp displacement loss in `green_upper_damped_global_bound_ae`. -/
theorem green_exterior_exponent_absorption (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ N : ℝ, ∀ n x y i j d : ℝ, N ≤ n → 1 ≤ n →
      |x| ≤ C*n → |y| ≤ C*n → 1 ≤ d →
      8*(C+1)*n < max |i| |j| →
      3*K*(n+|i|+|j|+3) - ((i-x)^2+(j-y)^2)/4 ≤
        -(y-x)^2/(4*d) - ((i-x)^2+(j-y)^2)/64 - n := by
  let A := 3*K*(1+2*C)
  let B := 9*K+144*K^2
  refine ⟨A+B+2, ?_⟩
  intro n x y i j d hN hn hx hy hd hext
  have hn0 : 0 ≤ n := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  -- A large enough scale absorbs the remaining linear and constant costs.
  have hprod := mul_nonneg (show 0 ≤ n-(A+B+2) by linarith) hn0
  have hBn := mul_nonneg hB (show 0 ≤ n-1 by linarith)
  have hcost : 3*K*(n+2*C*n+3)+144*K^2+n ≤ n^2 := by
    dsimp [A, B] at hprod hBn
    nlinarith
  have hlin := green_exterior_linear_absorption C K n x y i j hK hx hy
  have hdist := green_exterior_distance_bound C n x y i j hC hn0 hx hy hext
  have hdisp : (y-x)^2/(4*d) ≤ (y-x)^2/4 := by
    have h := div_le_self (sq_nonneg (y-x)) hd
    have heq : (y-x)^2/(4*d) = ((y-x)^2/d)/4 := by ring
    rw [heq]
    linarith
  have hq : 0 ≤ (i-x)^2+(j-y)^2 := by positivity
  -- Retain a positive Gaussian fraction after paying both costs.
  have hneg : -(y-x)^2/(4*d) = -((y-x)^2/(4*d)) := by ring
  rw [hneg]
  have hquad : 3*K*(n+|i|+|j|+3) - ((i-x)^2+(j-y)^2)/4 ≤
      -((y-x)^2/(4*d)) - ((i-x)^2+(j-y)^2)/64 - n - n^2 := by
    linarith [sq_nonneg (y-x), sq_nonneg n]
  linarith [sq_nonneg n]

/-- The exterior sum of the literal damped weights from
`green_upper_damped_global_bound_ae` has the sharp Gaussian rate, under the
stated linear envelope and the unit-cell integrability inputs. -/
theorem green_upper_exterior_damped_sum_bound
    (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ N : ℝ, ∀ (n s a b t x y α : ℝ) (E : ℝ → ℝ → ℝ),
      N ≤ n → 1 ≤ n → |x| ≤ C*n → |y| ≤ C*n → 1 ≤ t-s →
      (∀ p q, |E p q| ≤ K*(n+|p|+|q|+1)) →
      (∀ i j : ℤ, IntegrableOn (fun u => Real.exp (E u (j : ℝ)))
        (Icc (i : ℝ) ((i : ℝ)+1))) →
      (∀ i j : ℤ, IntegrableOn (fun w => Real.exp (E ((i : ℝ)+1) w))
        (Icc (j : ℝ) ((j : ℝ)+1))) →
      (∑' ij : ℤ × ℤ, if 8*(C+1)*n < max |(ij.1 : ℝ)| |(ij.2 : ℝ)| then
        ENNReal.ofReal ((2/Real.pi) * Real.exp (9-(y-x)^2/(4*(t-s)) + α*(b-a) -
          E ((ij.1 : ℝ)+1) (ij.2 : ℝ) -
          (((ij.1 : ℝ)-x)^2+((ij.2 : ℝ)-y)^2)/4) *
          (∫ u in Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1), Real.exp (E u (ij.2 : ℝ))) *
          (∫ w in Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1), Real.exp (E ((ij.1 : ℝ)+1) w)))
        else 0) ≤ ENNReal.ofReal (Real.exp (α*(b-a)-(y-x)^2/(2*(t-s)))) := by
  classical
  obtain ⟨N₀, hN₀⟩ := green_exterior_exponent_absorption C K hC hK
  obtain ⟨Q, hQ, hQbound⟩ := green_exterior_gaussian_product_sum_uniform
  let L : ℝ := (2/Real.pi) * Real.exp 9 * Q
  refine ⟨max N₀ L, ?_⟩
  intro n s a b t x y α E hn hn1 hx hy hd hE hi hj
  have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hL : L ≤ n := le_trans (le_max_right _ _) hn
  let G : ℤ × ℤ → ℝ := fun ij =>
    Real.exp (-(((ij.1 : ℝ)-x)^2+((ij.2 : ℝ)-y)^2)/64)
  let P : ℝ := (2/Real.pi) * Real.exp (9 + α*(b-a) - (y-x)^2/(2*(t-s)) - n)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  obtain ⟨hG, hGQ⟩ := hQbound x y
  change Summable G at hG
  change (∑' ij, G ij) ≤ Q at hGQ
  -- Bound each exterior weight using the three middle factors and exponent absorption.
  have hmajor (ij : ℤ × ℤ) :
      (if 8*(C+1)*n < max |(ij.1 : ℝ)| |(ij.2 : ℝ)| then
        ENNReal.ofReal ((2/Real.pi) * Real.exp (9-(y-x)^2/(4*(t-s)) + α*(b-a) -
          E ((ij.1 : ℝ)+1) (ij.2 : ℝ) -
          (((ij.1 : ℝ)-x)^2+((ij.2 : ℝ)-y)^2)/4) *
          (∫ u in Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1), Real.exp (E u (ij.2 : ℝ))) *
          (∫ w in Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1), Real.exp (E ((ij.1 : ℝ)+1) w)))
        else 0) ≤ ENNReal.ofReal (P * G ij) := by
    split_ifs with hext
    · apply ENNReal.ofReal_le_ofReal
      have hm := green_exterior_middle_factors_bound E K n (ij.1 : ℝ) (ij.2 : ℝ)
        hK hE (hi ij.1 ij.2) (hj ij.1 ij.2)
      have ha := hN₀ n x y (ij.1 : ℝ) (ij.2 : ℝ) (t-s)
        hn₀ hn1 hx hy hd hext
      let A : ℝ := 9-(y-x)^2/(4*(t-s)) + α*(b-a) -
        (((ij.1 : ℝ)-x)^2+((ij.2 : ℝ)-y)^2)/4
      have hpos : 0 ≤ (2/Real.pi) * Real.exp A := by positivity
      have hfac := mul_le_mul_of_nonneg_left hm hpos
      have hrewrite :
          (2/Real.pi) * Real.exp (9-(y-x)^2/(4*(t-s)) + α*(b-a) -
            E ((ij.1 : ℝ)+1) (ij.2 : ℝ) -
            (((ij.1 : ℝ)-x)^2+((ij.2 : ℝ)-y)^2)/4) =
          ((2/Real.pi) * Real.exp A) * Real.exp (-E ((ij.1 : ℝ)+1) (ij.2 : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [A]
        ring
      rw [hrewrite]
      calc
        _ = ((2/Real.pi) * Real.exp A) * (Real.exp (-E ((ij.1 : ℝ)+1) (ij.2 : ℝ)) *
            (∫ u in Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1), Real.exp (E u (ij.2 : ℝ))) *
            (∫ w in Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1), Real.exp (E ((ij.1 : ℝ)+1) w))) := by ring
        _ ≤ ((2/Real.pi) * Real.exp A) * Real.exp (3*K*(n+|(ij.1 : ℝ)|+|(ij.2 : ℝ)|+3)) := hfac
        _ ≤ P * G ij := by
          dsimp [P, G]
          simp only [mul_assoc, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          dsimp [A]
          have hneg : -(y-x)^2/(4*(t-s)) = -((y-x)^2/(4*(t-s))) := by ring
          rw [hneg] at ha
          have hdiv : (y-x)^2/(2*(t-s)) = 2*((y-x)^2/(4*(t-s))) := by
            have hne : t-s ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hd)
            field_simp; ring
          rw [hdiv]
          linarith
    · exact bot_le
  -- Sum the nonnegative majorant, then use the uniform Gaussian bound.
  have hsum : (∑' ij : ℤ × ℤ, ENNReal.ofReal (P * G ij)) ≤
      ENNReal.ofReal (P * Q) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ij => mul_nonneg hP (Real.exp_nonneg _))
      (hG.mul_left P), tsum_mul_left]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hGQ hP)
  -- The exponential margin pays the fixed prefactor uniformly in the shifts.
  have hexp : L ≤ Real.exp n := by
    have h := Real.add_one_le_exp n
    linarith
  have hfinal : P*Q ≤ Real.exp (α*(b-a)-(y-x)^2/(2*(t-s))) := by
    have he := mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ Real.exp (α*(b-a)-(y-x)^2/(2*(t-s))-n) by positivity)
    dsimp [L, P] at *
    rw [← Real.exp_add] at he
    have hh : α*(b-a)-(y-x)^2/(2*(t-s))-n+n =
        α*(b-a)-(y-x)^2/(2*(t-s)) := by ring
    rw [hh] at he
    rw [show 9 + α*(b-a) - (y-x)^2/(2*(t-s)) - n =
      9 + (α*(b-a)-(y-x)^2/(2*(t-s))-n) by ring, Real.exp_add]
    nlinarith
  exact (ENNReal.tsum_le_tsum hmajor).trans (hsum.trans (ENNReal.ofReal_le_ofReal hfinal))
end KPZErgodicity

end
