module

public import PathLaws.Polymer.OCY.TodaRowLiftPositiveFactors

@[expose] public section

/-! # Directional bounds for finite-start Toda rows -/

open MeasureTheory Set
open scoped NNReal Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- The occupation identity `rowPrimitive_occupation` transfers a pointwise
absolute bound on paths to the corresponding bound on their primitives. -/
theorem abs_rowPrimitive_le (t : ℝ≥0) (f g : C(Iic t, ℝ)) (C : ℝ)
    (h : ∀ v, |f v| ≤ C * g v) (u : Iic t) :
    |rowPrimitive t f u| ≤ C * rowPrimitive t g u := by
  -- Both restricted paths are integrable against the prefix occupation measure.
  have hf := rowPrimitive_occupation t f u
  have hg := rowPrimitive_occupation t g u
  rw [hf.2, hg.2, ← integral_const_mul]
  -- Integrate the pointwise envelope after taking the absolute integral bound.
  exact abs_integral_le_integral_abs.trans
    (integral_mono_ae hf.1.abs (hg.1.const_mul C)
      (Filter.Eventually.of_forall fun v => h ⟨v.1, v.2.trans u.2⟩))

/-- The factor recurrence `rowPositiveFactors_cast` defines a jointly smooth
family of paths, with terminal case `rowPositiveFactors_last`. -/
theorem contDiff_rowPositiveFactors (m : ℕ) (t : ℝ≥0) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun dp : (Fin (m + 1) → C(Iic t, ℝ)) ×
      (Fin m → C(Iic t, ℝ)) => rowPositiveFactors m t dp.1 dp.2) := by
  apply contDiff_pi.mpr
  intro j
  induction j using Fin.reverseInduction with
  | last =>
    -- The terminal path is constantly one.
    simp only [rowPositiveFactors_last]
    exact contDiff_const
  | @cast i ih =>
    -- The predecessor integrates the product of the exponential and successor.
    have he := (contDiff_path_exp t n).comp
      (((contDiff_apply ℝ _ i.succ).comp contDiff_fst).sub
        ((contDiff_apply ℝ _ i).comp contDiff_snd))
    have hp := (contDiff_rowPrimitive t n).comp (he.mul ih)
    have heq : (fun dp : (Fin (m + 1) → C(Iic t, ℝ)) ×
        (Fin m → C(Iic t, ℝ)) => rowPositiveFactors m t dp.1 dp.2 i.castSucc) =
        (fun dp => 1 + rowPrimitive t
          ((⟨fun u => Real.exp (dp.1 i.succ u - dp.2 i u), by fun_prop⟩ :
            C(Iic t, ℝ)) * rowPositiveFactors m t dp.1 dp.2 i.succ)) := by
      funext dp
      rw [rowPositiveFactors_cast]
      rfl
    rw [heq]
    exact contDiff_const.add hp

/-- Along affine inputs, each factor is a smooth path-valued curve, by
`contDiff_rowPositiveFactors`. -/
theorem contDiff_rowPositiveFactors_affine (m : ℕ) (t : ℝ≥0) (n : WithTop ℕ∞)
    (d h : Fin (m + 1) → C(Iic t, ℝ)) (p k : Fin m → C(Iic t, ℝ))
    (j : Fin (m + 1)) :
    ContDiff ℝ n (fun y : ℝ => rowPositiveFactors m t (d + y • h) (p + y • k) j) := by
  -- Compose the joint smoothness with the two affine input curves.
  have hid : ContDiff ℝ n (fun y : ℝ => y) := contDiff_id
  have hdh : ContDiff ℝ n (fun y : ℝ => y • h) := hid.smul_const h
  have hpk : ContDiff ℝ n (fun y : ℝ => y • k) := hid.smul_const k
  have hd : ContDiff ℝ n (fun y : ℝ => d + y • h) :=
    contDiff_const.add hdh
  have hp : ContDiff ℝ n (fun y : ℝ => p + y • k) :=
    contDiff_const.add hpk
  have hf := (contDiff_rowPositiveFactors m t n).comp (hd.prodMk hp)
  exact (contDiff_pi.mp hf) j

/-- The predecessor derivative is the primitive of the product rule, using
`rowPositiveFactors_cast` and `rowPrimitiveCLM`. -/
theorem hasDerivAt_rowPositiveFactors_cast_affine (m : ℕ) (t : ℝ≥0)
    (d h : Fin (m + 1) → C(Iic t, ℝ)) (p k : Fin m → C(Iic t, ℝ))
    (i : Fin m) (x : ℝ) :
    HasDerivAt (fun y : ℝ => rowPositiveFactors m t (d + y • h) (p + y • k) i.castSucc)
      (rowPrimitive t
        ((⟨fun v => Real.exp ((d + x • h) i.succ v - (p + x • k) i v), by fun_prop⟩ :
          C(Iic t, ℝ)) *
          ((h i.succ - k i) * rowPositiveFactors m t (d + x • h) (p + x • k) i.succ +
            deriv (fun y : ℝ => rowPositiveFactors m t (d + y • h) (p + y • k) i.succ) x))) x := by
  let q : ℝ → C(Iic t, ℝ) := fun y => (d i.succ + y • h i.succ) - (p i + y • k i)
  have hq : HasDerivAt q (h i.succ - k i) x := by
    simpa only [one_smul, Pi.sub_apply, Pi.sub_def, id_eq, q] using ((((hasDerivAt_id x).smul_const (h i.succ)).const_add (d i.succ)).sub
      (((hasDerivAt_id x).smul_const (k i)).const_add (p i)))
  -- Differentiate the Banach exponential and the successor path.
  have he := (hasFDerivAt_exp (𝕂 := ℝ) (x := q x)).comp_hasDerivAt x hq
  have hs := ((contDiff_rowPositiveFactors_affine m t 1 d h p k i.succ).differentiable
    (by norm_num) x).hasDerivAt
  have hi := (rowPrimitiveCLM t).hasFDerivAt.comp_hasDerivAt x (he.mul hs)
  change HasDerivAt (fun y => rowPrimitive t (NormedSpace.exp (q y) *
      rowPositiveFactors m t (d + y • h) (p + y • k) i.succ))
    (rowPrimitive t ((NormedSpace.exp (q x) * (h i.succ - k i)) *
      rowPositiveFactors m t (d + x • h) (p + x • k) i.succ + NormedSpace.exp (q x) *
      deriv (fun y : ℝ => rowPositiveFactors m t (d + y • h) (p + y • k) i.succ) x)) x at hi
  have hE (y : ℝ) : NormedSpace.exp (q y) =
      (⟨fun v => Real.exp ((d + y • h) i.succ v - (p + y • k) i v), by fun_prop⟩ : C(Iic t, ℝ)) := by
    ext v
    change NormedSpace.exp (q y) v = Real.exp (q y v)
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ v) (continuous_eval_const v) (q y)
  -- Identify the recurrence and rearrange the product-rule derivative.
  have heq : (fun y : ℝ => rowPositiveFactors m t (d + y • h) (p + y • k) i.castSucc) =
      (fun y => 1 + rowPrimitive t (NormedSpace.exp (q y) *
        rowPositiveFactors m t (d + y • h) (p + y • k) i.succ)) := by
    funext y
    rw [rowPositiveFactors_cast, hE]
    rfl
  rw [heq]
  convert hi.const_add 1 using 1
  rw [hE]
  congr 1
  ext v
  simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply]
  ring

/-- The differentiated product rule for `rowPositiveFactors_cast` gives the
three terms in the second affine derivative. -/
theorem hasDerivAt_deriv_rowPositiveFactors_cast_affine (m : ℕ) (t : ℝ≥0)
    (d h : Fin (m + 1) → C(Iic t, ℝ)) (p k : Fin m → C(Iic t, ℝ))
    (i : Fin m) (x : ℝ) :
    HasDerivAt (fun y : ℝ => deriv (fun z : ℝ =>
      rowPositiveFactors m t (d + z • h) (p + z • k) i.castSucc) y)
      (rowPrimitive t
        ((⟨fun v => Real.exp ((d + x • h) i.succ v - (p + x • k) i v), by fun_prop⟩ :
          C(Iic t, ℝ)) *
          ((h i.succ - k i) ^ 2 * rowPositiveFactors m t (d + x • h) (p + x • k) i.succ +
            2 • ((h i.succ - k i) * deriv (fun y : ℝ =>
              rowPositiveFactors m t (d + y • h) (p + y • k) i.succ) x) +
            deriv (fun y : ℝ => deriv (fun z : ℝ =>
              rowPositiveFactors m t (d + z • h) (p + z • k) i.succ) y) x))) x := by
  let q : ℝ → C(Iic t, ℝ) := fun y => (d i.succ + y • h i.succ) - (p i + y • k i)
  let a : C(Iic t, ℝ) := h i.succ - k i
  let F : ℝ → C(Iic t, ℝ) := fun y => rowPositiveFactors m t (d + y • h) (p + y • k) i.succ
  have hq : HasDerivAt q a x := by
    simpa only [one_smul, Pi.sub_apply, Pi.sub_def, id_eq, q, a] using
      ((((hasDerivAt_id x).smul_const (h i.succ)).const_add (d i.succ)).sub
        (((hasDerivAt_id x).smul_const (k i)).const_add (p i)))
  have he := (hasFDerivAt_exp (𝕂 := ℝ) (x := q x)).comp_hasDerivAt x hq
  have hs : HasDerivAt F (deriv F x) x :=
    ((contDiff_rowPositiveFactors_affine m t 2 d h p k i.succ).differentiable
      (by norm_num) x).hasDerivAt
  have hs' : HasDerivAt (deriv F) (deriv (deriv F) x) x :=
    ((contDiff_rowPositiveFactors_affine m t 2 d h p k i.succ).differentiable_deriv_two x).hasDerivAt
  -- Differentiate the first product-rule integrand under the linear primitive.
  have hp := (rowPrimitiveCLM t).hasFDerivAt.comp_hasDerivAt x
    (he.mul ((hs.const_mul a).add hs'))
  change HasDerivAt (fun y => rowPrimitive t (NormedSpace.exp (q y) * (a * F y + deriv F y)))
    (rowPrimitive t ((NormedSpace.exp (q x) * a) * (a * F x + deriv F x) +
      NormedSpace.exp (q x) * (a * deriv F x + deriv (deriv F) x))) x at hp
  have hE (y : ℝ) : NormedSpace.exp (q y) =
      (⟨fun v => Real.exp ((d + y • h) i.succ v - (p + y • k) i v), by fun_prop⟩ : C(Iic t, ℝ)) := by
    ext v
    change NormedSpace.exp (q y) v = Real.exp (q y v)
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ v) (continuous_eval_const v) (q y)
  have heq : (fun y : ℝ => deriv (fun z : ℝ =>
      rowPositiveFactors m t (d + z • h) (p + z • k) i.castSucc) y) =
      (fun y => rowPrimitive t (NormedSpace.exp (q y) * (a * F y + deriv F y))) := by
    funext y
    rw [(hasDerivAt_rowPositiveFactors_cast_affine m t d h p k i y).deriv, hE]
  rw [heq]
  convert hp using 1
  rw [hE]
  congr 1
  ext v
  simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.pow_apply,
    ContinuousMap.smul_apply]
  ring

/-- The last positive factor has zero first and second affine derivatives, by
`rowPositiveFactors_last`. -/
theorem rowPositiveFactors_last_affine_derivatives (m : ℕ) (t : ℝ≥0)
    (d h : Fin (m + 1) → C(Iic t, ℝ)) (p k : Fin m → C(Iic t, ℝ))
    (u : Iic t) (x : ℝ) :
    deriv (fun y : ℝ => rowPositiveFactors m t (d + y • h) (p + y • k)
      (Fin.last m) u) x = 0 ∧
    deriv (fun y : ℝ => deriv (fun z : ℝ => rowPositiveFactors m t
      (d + z • h) (p + z • k) (Fin.last m) u) y) x = 0 := by
  -- The last factor is the constant one along the whole curve.
  have heq : (fun y : ℝ => rowPositiveFactors m t (d + y • h) (p + y • k)
      (Fin.last m) u) = fun _ => (1 : ℝ) := by
    funext y
    simp only [rowPositiveFactors_last, ContinuousMap.one_apply]
  rw [heq]
  simp only [deriv_const, and_self]

/-- The first directional estimate follows from `rowPositiveFactors_cast`,
`hasDerivAt_rowPositiveFactors_cast_affine`, and `rowPrimitive_occupation`. -/
theorem abs_deriv_rowPositiveFactors_affine_le (m : ℕ) (t : ℝ≥0)
    (d h : Fin (m + 1) → C(Iic t, ℝ)) (p k : Fin m → C(Iic t, ℝ))
    (D : ℝ) (hD : 0 ≤ D)
    (hedge : ∀ (i : Fin m) (v : Iic t), |h i.succ v - k i v| ≤ D)
    (j : Fin (m + 1)) (u : Iic t) (x : ℝ) :
    |deriv (fun y : ℝ => rowPositiveFactors m t (d + y • h) (p + y • k) j u) x| ≤
      (m - j.val : ℕ) * D * rowPositiveFactors m t (d + x • h) (p + x • k) j u := by
  induction j using Fin.reverseInduction generalizing u x with
  | last =>
    -- The last factor is one and its derivative is zero.
    have hz := (rowPositiveFactors_last_affine_derivatives m t d h p k u x).1
    simp only [Fin.val_last, Nat.sub_self, Nat.cast_zero, zero_mul, hz, abs_zero, le_refl]
  | @cast i ih =>
    let F : ℝ → C(Iic t, ℝ) := fun y => rowPositiveFactors m t (d + y • h) (p + y • k) i.succ
    let E : C(Iic t, ℝ) := ⟨fun v => Real.exp ((d + x • h) i.succ v - (p + x • k) i v), by fun_prop⟩
    let B : C(Iic t, ℝ) := E * ((h i.succ - k i) * F x + deriv F x)
    let A : C(Iic t, ℝ) := E * F x
    let c : ℝ := (m - i.val : ℕ) * D
    -- Evaluation commutes with the derivative of the successor path.
    have hproj (v : Iic t) : deriv (fun y => F y v) x = deriv F x v := by
      have hs := ((contDiff_rowPositiveFactors_affine m t 1 d h p k i.succ).differentiable
        (by norm_num) x).hasDerivAt
      exact ((ContinuousMap.evalCLM ℝ v).hasFDerivAt.comp_hasDerivAt x hs).deriv
    have hi (v : Iic t) : |deriv F x v| ≤ ((m - i.succ.val : ℕ) : ℝ) * D * F x v := by
      rw [← hproj]
      exact ih v x
    have hr : ((m - i.val : ℕ) : ℝ) = ((m - i.succ.val : ℕ) : ℝ) + 1 := by
      have hn : m - i.val = (m - i.succ.val) + 1 := by
        simp only [Fin.val_succ]
        omega
      rw [hn, Nat.cast_add, Nat.cast_one]
    -- The product-rule integrand is dominated by c times the positive integrand.
    have hb (v : Iic t) : |B v| ≤ c * A v := by
      have hp : 0 ≤ F x v := le_trans zero_le_one (one_le_rowPositiveFactors _ _ _ _ _ _)
      have he : 0 ≤ E v := (Real.exp_pos _).le
      have hh := hedge i v
      have hv := hi v
      change |E v * ((h i.succ v - k i v) * F x v + deriv F x v)| ≤ c * (E v * F x v)
      rw [abs_mul, abs_of_nonneg he]
      have hprod : |(h i.succ v - k i v) * F x v| ≤ D * F x v := by
        rw [abs_mul, abs_of_nonneg hp]
        exact mul_le_mul_of_nonneg_right hh hp
      have hsum := (abs_add_le ((h i.succ v - k i v) * F x v) (deriv F x v)).trans
        (add_le_add hprod hv)
      have heq : c * (E v * F x v) = E v * (D * F x v +
          ((m - i.succ.val : ℕ) : ℝ) * D * F x v) := by
        dsimp only [c]
        rw [hr]
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hsum he
    -- Integrate the envelope and absorb the extra one in the predecessor factor.
    have hprim := abs_rowPrimitive_le t B A c hb u
    have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) hD
    have hfac : rowPositiveFactors m t (d + x • h) (p + x • k) i.castSucc u =
        1 + rowPrimitive t A u := by
      rw [rowPositiveFactors_cast]
      rfl
    have hd := (ContinuousMap.evalCLM ℝ u).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_rowPositiveFactors_cast_affine m t d h p k i x)
    change HasDerivAt (fun y : ℝ => rowPositiveFactors m t (d + y • h) (p + y • k) i.castSucc u)
      (rowPrimitive t B u) x at hd
    rw [hd.deriv, hfac]
    change |rowPrimitive t B u| ≤ c * (1 + rowPrimitive t A u)
    linarith

/-- The second directional estimate follows from the three-term product rule
`hasDerivAt_deriv_rowPositiveFactors_cast_affine` and `rowPrimitive_occupation`. -/
theorem abs_deriv_deriv_rowPositiveFactors_affine_le (m : ℕ) (t : ℝ≥0)
    (d h : Fin (m + 1) → C(Iic t, ℝ)) (p k : Fin m → C(Iic t, ℝ))
    (D : ℝ) (hD : 0 ≤ D)
    (hedge : ∀ (i : Fin m) (v : Iic t), |h i.succ v - k i v| ≤ D)
    (j : Fin (m + 1)) (u : Iic t) (x : ℝ) :
    |deriv (fun y : ℝ => deriv (fun z : ℝ =>
      rowPositiveFactors m t (d + z • h) (p + z • k) j u) y) x| ≤
      (((m - j.val : ℕ) : ℝ) * D) ^ 2 *
        rowPositiveFactors m t (d + x • h) (p + x • k) j u := by
  induction j using Fin.reverseInduction generalizing u x with
  | last =>
    -- The terminal factor is constant.
    have hz := (rowPositiveFactors_last_affine_derivatives m t d h p k u x).2
    simp [hz]
  | @cast i ih =>
    let F : ℝ → C(Iic t, ℝ) := fun y => rowPositiveFactors m t (d + y • h) (p + y • k) i.succ
    let a : C(Iic t, ℝ) := h i.succ - k i
    let E : C(Iic t, ℝ) := ⟨fun v => Real.exp ((d + x • h) i.succ v - (p + x • k) i v), by fun_prop⟩
    let B : C(Iic t, ℝ) := E * (a ^ 2 * F x + 2 • (a * deriv F x) + deriv (deriv F) x)
    let A : C(Iic t, ℝ) := E * F x
    let r : ℝ := (m - i.succ.val : ℕ) * D
    let c : ℝ := ((m - i.val : ℕ) * D) ^ 2
    -- Evaluation commutes with both derivatives of the smooth successor path.
    have hproj (y : ℝ) (v : Iic t) : deriv (fun z => F z v) y = deriv F y v := by
      have hs := ((contDiff_rowPositiveFactors_affine m t 2 d h p k i.succ).differentiable
        (by norm_num) y).hasDerivAt
      exact ((ContinuousMap.evalCLM ℝ v).hasFDerivAt.comp_hasDerivAt y hs).deriv
    have hproj₂ (v : Iic t) : deriv (fun y => deriv (fun z => F z v) y) x = deriv (deriv F) x v := by
      have heq : (fun y => deriv (fun z => F z v) y) = fun y => deriv F y v := by
        funext y
        exact hproj y v
      rw [heq]
      have hs := ((contDiff_rowPositiveFactors_affine m t 2 d h p k i.succ).differentiable_deriv_two x).hasDerivAt
      exact ((ContinuousMap.evalCLM ℝ v).hasFDerivAt.comp_hasDerivAt x hs).deriv
    have hfirst (v : Iic t) : |deriv F x v| ≤ r * F x v := by
      rw [← hproj]
      exact abs_deriv_rowPositiveFactors_affine_le m t d h p k D hD hedge i.succ v x
    have hsecond (v : Iic t) : |deriv (deriv F) x v| ≤ r ^ 2 * F x v := by
      rw [← hproj₂]
      exact ih v x
    have hrank : ((m - i.val : ℕ) : ℝ) = ((m - i.succ.val : ℕ) : ℝ) + 1 := by
      have hn : m - i.val = (m - i.succ.val) + 1 := by
        simp only [Fin.val_succ]
        omega
      rw [hn, Nat.cast_add, Nat.cast_one]
    have hr : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) hD
    -- Bound the three product-rule terms by the binomial-square envelope.
    have hb (v : Iic t) : |B v| ≤ c * A v := by
      have hp : 0 ≤ F x v := le_trans zero_le_one (one_le_rowPositiveFactors _ _ _ _ _ _)
      have he : 0 ≤ E v := (Real.exp_pos _).le
      have ha : |a v| ≤ D := hedge i v
      have hsq : |a v ^ 2| ≤ D ^ 2 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      have h₁ : |a v ^ 2 * F x v| ≤ D ^ 2 * F x v := by
        rw [abs_mul, abs_of_nonneg hp]
        exact mul_le_mul_of_nonneg_right hsq hp
      have h₂ : |2 * (a v * deriv F x v)| ≤ 2 * (D * (r * F x v)) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul ha (hfirst v) (abs_nonneg _) hD) (by norm_num)
      have h₃ := hsecond v
      have hsum := (abs_add_le (a v ^ 2 * F x v + 2 * (a v * deriv F x v))
        (deriv (deriv F) x v)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      simp only [B, A, ContinuousMap.mul_apply, ContinuousMap.add_apply,
        ContinuousMap.pow_apply, nsmul_eq_mul]
      rw [abs_mul, abs_of_nonneg he]
      have heq : c * (E v * F x v) = E v * (D ^ 2 * F x v + 2 * (D * (r * F x v)) + r ^ 2 * F x v) := by
        dsimp only [c, r]
        rw [hrank]
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hsum.trans (add_le_add (add_le_add h₁ h₂) h₃)) he
    -- Integrate the envelope and absorb the extra one in the factor recurrence.
    have hprim := abs_rowPrimitive_le t B A c hb u
    have hc : 0 ≤ c := sq_nonneg _
    have hfac : rowPositiveFactors m t (d + x • h) (p + x • k) i.castSucc u =
        1 + rowPrimitive t A u := by
      rw [rowPositiveFactors_cast]
      rfl
    have hprojcast (y : ℝ) : deriv (fun z =>
        rowPositiveFactors m t (d + z • h) (p + z • k) i.castSucc u) y =
        deriv (fun z => rowPositiveFactors m t (d + z • h) (p + z • k) i.castSucc) y u := by
      have hs := (hasDerivAt_rowPositiveFactors_cast_affine m t d h p k i y)
      have hv := (ContinuousMap.evalCLM ℝ u).hasFDerivAt.comp_hasDerivAt y hs
      change HasDerivAt (fun z => rowPositiveFactors m t (d + z • h) (p + z • k) i.castSucc u) _ y at hv
      rw [hv.deriv, hs.deriv]
      rfl
    have heq : (fun y : ℝ => deriv (fun z => rowPositiveFactors m t (d + z • h) (p + z • k) i.castSucc u) y) =
        (fun y => deriv (fun z => rowPositiveFactors m t (d + z • h) (p + z • k) i.castSucc) y u) := by
      funext y
      exact hprojcast y
    have hd := (ContinuousMap.evalCLM ℝ u).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_deriv_rowPositiveFactors_cast_affine m t d h p k i x)
    change HasDerivAt (fun y => deriv (fun z => rowPositiveFactors m t (d + z • h) (p + z • k) i.castSucc) y u)
      (rowPrimitive t B u) x at hd
    rw [heq, hd.deriv, hfac]
    change |rowPrimitive t B u| ≤ c * (1 + rowPrimitive t A u)
    linarith

/-- The positive-factor estimates and `one_le_rowPositiveFactors` yield the
first and second logarithmic derivative bounds. -/
theorem rowPositiveFactors_log_affine_bounds (m : ℕ) (t : ℝ≥0)
    (d h : Fin (m + 1) → C(Iic t, ℝ)) (p k : Fin m → C(Iic t, ℝ))
    (D : ℝ) (hD : 0 ≤ D)
    (hedge : ∀ (i : Fin m) (v : Iic t), |h i.succ v - k i v| ≤ D)
    (j : Fin (m + 1)) (u : Iic t) (x : ℝ) :
    |deriv (fun y : ℝ => Real.log (rowPositiveFactors m t (d + y • h) (p + y • k) j u)) x| ≤
        ((m - j.val : ℕ) : ℝ) * D ∧
    |deriv (fun y : ℝ => deriv (fun z : ℝ => Real.log
        (rowPositiveFactors m t (d + z • h) (p + z • k) j u)) y) x| ≤
        2 * (((m - j.val : ℕ) : ℝ) * D) ^ 2 := by
  let F : ℝ → ℝ := fun y => rowPositiveFactors m t (d + y • h) (p + y • k) j u
  let c : ℝ := ((m - j.val : ℕ) : ℝ) * D
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) hD
  have hp (y : ℝ) : 1 ≤ F y := one_le_rowPositiveFactors _ _ _ _ _ _
  have hf : ContDiff ℝ 2 F := by
    change ContDiff ℝ 2 (fun y => (ContinuousMap.evalCLM ℝ u)
      (rowPositiveFactors m t (d + y • h) (p + y • k) j))
    exact (ContinuousMap.evalCLM ℝ u).contDiff.comp (contDiff_rowPositiveFactors_affine m t 2 d h p k j)
  have hd (y : ℝ) : HasDerivAt F (deriv F y) y := (hf.differentiable (by norm_num) y).hasDerivAt
  have hd₂ (y : ℝ) : HasDerivAt (deriv F) (deriv (deriv F) y) y :=
    (hf.differentiable_deriv_two y).hasDerivAt
  have hlog (y : ℝ) : deriv (fun z => Real.log (F z)) y = deriv F y / F y :=
    ((hd y).log (by linarith [hp y])).deriv
  -- Divide the first relative bound by the positive factor.
  have hfirst : |deriv F x / F x| ≤ c := by
    rw [abs_div, abs_of_pos (by linarith [hp x] : 0 < F x)]
    apply (div_le_iff₀ (by linarith [hp x] : 0 < F x)).2
    exact abs_deriv_rowPositiveFactors_affine_le m t d h p k D hD hedge j u x
  have hsecond : |deriv (deriv F) x / F x| ≤ c ^ 2 := by
    rw [abs_div, abs_of_pos (by linarith [hp x] : 0 < F x)]
    apply (div_le_iff₀ (by linarith [hp x] : 0 < F x)).2
    exact abs_deriv_deriv_rowPositiveFactors_affine_le m t d h p k D hD hedge j u x
  -- The logarithmic second derivative is the quotient derivative.
  have hlog₂ : deriv (fun y => deriv (fun z => Real.log (F z)) y) x =
      deriv (deriv F) x / F x - (deriv F x / F x) ^ 2 := by
    have heq : (fun y => deriv (fun z => Real.log (F z)) y) = fun y => deriv F y / F y := funext hlog
    rw [heq]
    have ht := ((hd₂ x).div (hd x) (by linarith [hp x] : F x ≠ 0)).deriv
    change deriv (fun y => deriv F y / F y) x = _ at ht
    rw [ht]
    field_simp
  constructor
  · rw [hlog]
    exact hfirst
  · rw [hlog₂]
    have hsq : (deriv F x / F x) ^ 2 ≤ c ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hc).2 hfirst
    have ha := abs_add_le (deriv (deriv F) x / F x) (-((deriv F x / F x) ^ 2))
    rw [← sub_eq_add_neg, abs_neg] at ha
    have hsqa : |(deriv F x / F x) ^ 2| = (deriv F x / F x) ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [hsqa] at ha
    linarith

/-- The coordinate identities `rowCoordinates_zero_factor` and
`rowCoordinates_succ_factor` give uniform first and second affine bounds. -/
theorem rowCoordinates_affine_derivative_bounds (m : ℕ) (t : ℝ≥0)
    (d h : Fin (m + 1) → C(Iic t, ℝ)) (p k : Fin m → C(Iic t, ℝ))
    (D : ℝ) (hD : 0 ≤ D)
    (hedge : ∀ (i : Fin m) (v : Iic t), |h i.succ v - k i v| ≤ D)
    (j : Fin (m + 1)) (u : Iic t) (x : ℝ) :
    |deriv (fun y : ℝ => rowCoordinates m t (d + y • h) (p + y • k) j u) x| ≤
      ‖h‖ + 2 * m * D ∧
    |deriv (fun y : ℝ => deriv (fun z : ℝ =>
      rowCoordinates m t (d + z • h) (p + z • k) j u) y) x| ≤
      4 * ((m : ℝ) * D) ^ 2 := by
  let L : Fin (m + 1) → ℝ → ℝ := fun i y =>
    Real.log (rowPositiveFactors m t (d + y • h) (p + y • k) i u)
  let Q : ℝ → ℝ := fun y => rowCoordinates m t (d + y • h) (p + y • k) j u
  let A : ℝ → ℝ := fun y => (d + y • h) j u
  let c : ℝ := (m : ℝ) * D
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) hD
  -- Every coordinate is its driver plus one log factor minus another.
  obtain ⟨a, b, hrep⟩ : ∃ a b : Fin (m + 1), ∀ y, Q y = A y + L a y - L b y := by
    cases j using Fin.cases with
    | zero =>
      refine ⟨0, Fin.last m, ?_⟩
      intro y
      change rowCoordinates m t (d + y • h) (p + y • k) 0 u = _
      rw [rowCoordinates_zero_factor]
      simp only [L, rowPositiveFactors_last, ContinuousMap.one_apply, Real.log_one, sub_zero, A]
    | succ i =>
      refine ⟨i.succ, i.castSucc, ?_⟩
      intro y
      exact rowCoordinates_succ_factor m t (d + y • h) (p + y • k) i u
  -- The factor paths stay positive, so their logarithms remain twice differentiable.
  have hL (i : Fin (m + 1)) : ContDiff ℝ 2 (L i) := by
    have hf : ContDiff ℝ 2 (fun y : ℝ => rowPositiveFactors m t (d + y • h) (p + y • k) i u) := by
      change ContDiff ℝ 2 (fun y => (ContinuousMap.evalCLM ℝ u)
        (rowPositiveFactors m t (d + y • h) (p + y • k) i))
      exact (ContinuousMap.evalCLM ℝ u).contDiff.comp (contDiff_rowPositiveFactors_affine m t 2 d h p k i)
    exact hf.log (fun y => (lt_of_lt_of_le zero_lt_one (one_le_rowPositiveFactors _ _ _ _ _ _)).ne')
  have hbounds (i : Fin (m + 1)) : |deriv (L i) x| ≤ c ∧
      |deriv (deriv (L i)) x| ≤ 2 * c ^ 2 := by
    have hr : ((m - i.val : ℕ) : ℝ) * D ≤ c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m i.val)) hD
    have hr0 : 0 ≤ ((m - i.val : ℕ) : ℝ) * D := mul_nonneg (Nat.cast_nonneg _) hD
    have hb := rowPositiveFactors_log_affine_bounds m t d h p k D hD hedge i u x
    exact ⟨hb.1.trans hr, hb.2.trans (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hr0 hc).2 hr) (by norm_num))⟩
  have hA (y : ℝ) : HasDerivAt A (h j u) y := by
    have hh := (ContinuousMap.evalCLM ℝ u).hasFDerivAt.comp_hasDerivAt y
      (((hasDerivAt_id y).smul_const (h j)).const_add (d j))
    simp only [one_smul] at hh
    change HasDerivAt A (h j u) y at hh
    exact hh
  have hdriver : |h j u| ≤ ‖h‖ := by
    have hv : |h j u| ≤ ‖h j‖ := by simpa only [Real.norm_eq_abs] using (h j).norm_coe_le_norm u
    exact hv.trans (norm_le_pi_norm h j)
  -- Differentiate the coordinate identity twice and combine the two log bounds.
  have hfirst (y : ℝ) : HasDerivAt Q (h j u + deriv (L a) y - deriv (L b) y) y := by
    have ha := ((hL a).differentiable (by norm_num) y).hasDerivAt
    have hb := ((hL b).differentiable (by norm_num) y).hasDerivAt
    have hq := ((hA y).add ha).sub hb
    have heq : Q = fun z => A z + L a z - L b z := funext hrep
    rw [heq]
    exact hq
  have hsecond : HasDerivAt (deriv Q) (deriv (deriv (L a)) x - deriv (deriv (L b)) x) x := by
    have ha := ((hL a).differentiable_deriv_two x).hasDerivAt
    have hb := ((hL b).differentiable_deriv_two x).hasDerivAt
    have heq : deriv Q = fun y => h j u + deriv (L a) y - deriv (L b) y := funext fun y => (hfirst y).deriv
    rw [heq]
    exact (ha.const_add (h j u)).sub hb
  have ha := hbounds a
  have hb := hbounds b
  constructor
  · rw [(hfirst x).deriv]
    have ht := (abs_add_le (h j u) (deriv (L a) x)).trans (add_le_add hdriver ha.1)
    have hu := abs_add_le (h j u + deriv (L a) x) (-(deriv (L b) x))
    rw [← sub_eq_add_neg, abs_neg] at hu
    dsimp only [c] at *
    linarith
  · rw [hsecond.deriv]
    have hu := abs_add_le (deriv (deriv (L a)) x) (-(deriv (deriv (L b)) x))
    rw [← sub_eq_add_neg, abs_neg] at hu
    dsimp only [c] at *
    linarith

/-- The terminal `rowLift` bound follows from `rowCoordinates_affine_derivative_bounds`
when the upper and lower initial states vary with fixed driver increments. -/
theorem rowLift_initial_affine_derivative_bounds (m : ℕ) (t : ℝ≥0)
    (x H : Fin (m + 1) → ℝ) (p : C(Iic t, EuclideanSpace ℝ (Fin m)))
    (v : EuclideanSpace ℝ (Fin m)) (w : C(Iic t, ℝ))
    (D : ℝ) (hD : 0 ≤ D) (hedge : ∀ i : Fin m, |H i.succ - v i| ≤ D)
    (j : Fin (m + 1)) :
    |deriv (fun y : ℝ => rowLift m t (x + y • H)
      (p + y • ContinuousMap.const (Iic t) v) w ⟨t, le_rfl⟩ j) 0| ≤
        ‖fun i : Fin (m + 1) => ContinuousMap.const (Iic t) (H i)‖ + 2 * m * D ∧
    |deriv (fun y : ℝ => deriv (fun z : ℝ => rowLift m t (x + z • H)
      (p + z • ContinuousMap.const (Iic t) v) w ⟨t, le_rfl⟩ j) y) 0| ≤
        4 * ((m : ℝ) * D) ^ 2 := by
  let hd : Fin (m + 1) → C(Iic t, ℝ) := fun i => ContinuousMap.const _ (H i)
  let hk : Fin m → C(Iic t, ℝ) := fun i => ContinuousMap.const _ (v i)
  -- Constant shifts alter the lower paths, but cancel from the driver increments.
  have hlower (y : ℝ) : rowLower m t (p + y • ContinuousMap.const (Iic t) v) =
      rowLower m t p + y • hk := by
    funext i
    ext u
    simp only [rowLower, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply,
      PiLp.add_apply, PiLp.smul_apply, hk]
  have hdrive (y : ℝ) : rowDrive m t (x + y • H)
      (p + y • ContinuousMap.const (Iic t) v) w = rowDrive m t x p w + y • hd := by
    funext i
    ext u
    cases i using Fin.lastCases with
    | last =>
      simp only [rowDrive, Fin.snoc_last, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        ContinuousMap.const_apply, Pi.add_apply, Pi.smul_apply, ContinuousMap.smul_apply, hd]
      ring
    | cast i =>
      simp only [rowDrive, Fin.snoc_castSucc, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        ContinuousMap.const_apply, Pi.add_apply, Pi.smul_apply, ContinuousMap.smul_apply,
        rowLower, ContinuousMap.coe_mk, PiLp.add_apply, PiLp.smul_apply, hd]
      ring
  have hedges : ∀ (i : Fin m) (u : Iic t), |hd i.succ u - hk i u| ≤ D := by
    intro i u
    exact hedge i
  have heq : (fun y : ℝ => rowLift m t (x + y • H)
      (p + y • ContinuousMap.const (Iic t) v) w ⟨t, le_rfl⟩ j) =
      (fun y => rowCoordinates m t (rowDrive m t x p w + y • hd)
        (rowLower m t p + y • hk) j ⟨t, le_rfl⟩) := by
    funext y
    change rowCoordinates m t (rowDrive m t (x + y • H)
      (p + y • ContinuousMap.const (Iic t) v) w)
      (rowLower m t (p + y • ContinuousMap.const (Iic t) v)) j ⟨t, le_rfl⟩ = _
    rw [hdrive, hlower]
  rw [heq]
  exact rowCoordinates_affine_derivative_bounds m t (rowDrive m t x p w) hd
    (rowLower m t p) hk D hD hedges j ⟨t, le_rfl⟩ 0

end PathLaws.Polymer.OCY
