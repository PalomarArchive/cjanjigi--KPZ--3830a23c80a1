module

public import Mathlib

/-! Multilinear interpolation for the independently proved lattice input cited by `lm:Bus54`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology CompactlySupported

noncomputable section

namespace ErgodicTheory.Shape
/-- The integer lattice for the independent input to `lm:Bus54`. -/
abbrev Lattice (d : ℕ) := Fin d → ℤ
/-- Real coordinate space for the independent lattice input to `lm:Bus54`. -/
abbrev Point (d : ℕ) := Fin d → ℝ

/-- The coordinate inclusion of the lattice into real space; `lm:Bus54`. -/
def latticeCast {d : ℕ} (z : Lattice d) : Point d := fun i => (z i : ℝ)
/-- The coordinate lattice generator; `lm:Bus54`. -/
def latticeBasis {d : ℕ} (i : Fin d) : Lattice d := Pi.single i 1
/-- The finite lattice cube of integer radius; `lm:Bus54`. -/
def cube (d N : ℕ) : Finset (Lattice d) :=
  Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))
/-- The closed real coordinate box; `lm:Bus54`. -/
def box (d : ℕ) (R : ℝ) : Set (Point d) :=
  Icc (fun _ => -R) (fun _ => R)

/-- A corner of the unit lattice cube containing a point; `lm:Bus54`. -/
def corner {d : ℕ} (x : Point d) (b : Fin d → Bool) : Lattice d :=
  fun i => ⌊x i⌋ + if b i then 1 else 0
/-- The fractional coordinate in the half-open unit lattice cube; `lm:Bus54`. -/
def fraction {d : ℕ} (x : Point d) (i : Fin d) : ℝ :=
  x i - (⌊x i⌋ : ℝ)
/-- The multilinear corner weight; `lm:Bus54`. -/
def weight {d : ℕ} (x : Point d) (b : Fin d → Bool) : ℝ :=
  ∏ i, if b i then fraction x i else 1 - fraction x i
/-- The multilinear extension of prescribed lattice values; `lm:Bus54`. -/
def multilinearInterpolation {d : ℕ} (g : Lattice d → ℝ) (x : Point d) : ℝ :=
  ∑ b : Fin d → Bool, weight x b * g (corner x b)
/-- The increment across a positive coordinate edge; `lm:Bus54`. -/
def edgeDifference {d : ℕ} (g : Lattice d → ℝ)
    (z : Lattice d) (i : Fin d) : ℝ :=
  g (z + latticeBasis i) - g z
/-- The chosen cube-polynomial gradient, equal to the derivative off cube faces;
`lm:Bus54`. -/
def gradient {d : ℕ} (g : Lattice d → ℝ) (x : Point d) : Point d :=
  fun i => ∑ b : Fin d → Bool,
    if b i then 0 else
      (∏ j ∈ Finset.univ.erase i,
        if b j then fraction x j else 1 - fraction x j) *
      edgeDifference g (corner x b) i
/-- The interpolant at spatial scale n, divided by n; `lm:Bus54`. -/
def scaledInterpolation {d : ℕ} (g : Lattice d → ℝ) (n : ℕ+) (x : Point d) : ℝ :=
  multilinearInterpolation g ((n : ℝ) • x) / (n : ℝ)
/-- The finite sum of positive powers of coordinate edge increments; `lm:Bus54`. -/
def latticeEnergy {d : ℕ} (g : Lattice d → ℝ) (q : ℝ) (_hq : 0 < q) (N : ℕ) : ℝ :=
  ∑ z ∈ cube d N, ∑ i, |edgeDifference g z i| ^ q

/-- On positive exponents the lattice energy is the finite sum of edge powers;
this is the energy used in the independent lattice input to `lm:Bus54`. -/
theorem latticeEnergy_eq_sum {d : ℕ} (g : Lattice d → ℝ)
    (q : ℝ) (hq : 0 < q) (N : ℕ) :
    latticeEnergy g q hq N = ∑ z ∈ cube d N, ∑ i, |edgeDifference g z i| ^ q := rfl

/-- At an integer point all fractional coordinates vanish; independent lattice input to `lm:Bus54`. -/
@[simp] theorem fraction_castL {d : ℕ} (z : Lattice d) (i : Fin d) :
    fraction (latticeCast z) i = 0 := by
  simp only [fraction, latticeCast, Int.floor_intCast, sub_self]

/-- The zero corner is the only nonzero weight at a lattice point;
independent lattice input to `lm:Bus54`. -/
theorem weight_castL {d : ℕ} (z : Lattice d) (b : Fin d → Bool) :
    weight (latticeCast z) b = if b = (fun _ => false) then 1 else 0 := by
  classical
  by_cases hb : b = fun _ => false
  · subst b
    simp [weight]
  · obtain ⟨i, hi⟩ : ∃ i, b i = true := by
      by_contra h
      apply hb
      funext i
      cases hbi : b i
      · rfl
      · exact False.elim (h ⟨i, hbi⟩)
    rw [ite_eq_right hb]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The multilinear interpolant takes the prescribed lattice values;
independent lattice input to `lm:Bus54`. -/
theorem interp_castL {d : ℕ} (g : Lattice d → ℝ) (z : Lattice d) :
    multilinearInterpolation g (latticeCast z) = g z := by
  classical
  -- Only the zero corner contributes to the sum.
  simp only [multilinearInterpolation, weight_castL, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  funext i
  simp [corner, latticeCast]

/-- The polynomial used on a fixed unit cube in the independent lattice input to `lm:Bus54`. -/
def cubePolynomial {d : ℕ} (g : Lattice d → ℝ) (z : Lattice d)
    (x : Point d) : ℝ :=
  ∑ b : Fin d → Bool,
    (∏ i, if b i then x i - (z i : ℝ) else 1 - (x i - (z i : ℝ))) *
      g (fun i => z i + if b i then 1 else 0)

/-- Each fixed cube polynomial is differentiable; independent lattice input to `lm:Bus54`. -/
theorem differentiable_cubePolynomial {d : ℕ} (g : Lattice d → ℝ)
    (z : Lattice d) : Differentiable ℝ (cubePolynomial g z) := by
  classical
  apply Differentiable.fun_sum
  intro b _
  apply Differentiable.mul
  · intro x
    apply HasFDerivAt.differentiableAt
    apply HasFDerivAt.finsetProd
    intro i _
    apply DifferentiableAt.hasFDerivAt
    cases b i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  · exact differentiable_const _

/-- Off the cube faces the floor vector is locally constant;
independent lattice input to `lm:Bus54`. -/
theorem eventually_floor_eq {d : ℕ} (x : Point d)
    (hx : ∀ i, x i ≠ (⌊x i⌋ : ℝ)) :
    ∀ᶠ y in 𝓝 x, ∀ i, ⌊y i⌋ = ⌊x i⌋ := by
  apply Filter.eventually_all.mpr
  intro i
  have hlow : (⌊x i⌋ : ℝ) < x i :=
    (Int.floor_le (x i)).lt_of_ne (hx i).symm
  have hhigh : x i < (⌊x i⌋ : ℝ) + 1 := Int.lt_floor_add_one (x i)
  have hnhds := (continuous_apply i).continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds hlow hhigh)
  filter_upwards [hnhds] with y hy
  exact Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩

/-- Away from integer faces, the interpolant is locally one polynomial;
independent lattice input to `lm:Bus54`. -/
theorem interp_eventuallyEq_cubePolynomial {d : ℕ} (g : Lattice d → ℝ)
    (x : Point d) (hx : ∀ i, x i ≠ (⌊x i⌋ : ℝ)) :
    multilinearInterpolation g =ᶠ[𝓝 x] cubePolynomial g (fun i => ⌊x i⌋) := by
  filter_upwards [eventually_floor_eq x hx] with y hy
  unfold multilinearInterpolation weight fraction corner cubePolynomial
  simp only [hy]

/-- The interpolant is differentiable in the interior of every cube;
independent lattice input to `lm:Bus54`. -/
theorem differentiableAt_interp {d : ℕ} (g : Lattice d → ℝ)
    (x : Point d) (hx : ∀ i, x i ≠ (⌊x i⌋ : ℝ)) :
    DifferentiableAt ℝ (multilinearInterpolation g) x := by
  -- Differentiate the polynomial on a neighbourhood contained in the cube.
  exact (differentiable_cubePolynomial g (fun i => ⌊x i⌋) x).congr_of_eventuallyEq
    (interp_eventuallyEq_cubePolynomial g x hx)

/-- Integer-coordinate cube faces form a null set; independent lattice input to `lm:Bus54`. -/
theorem ae_not_on_cube_faces (d : ℕ) :
    ∀ᵐ x : Point d ∂volume, ∀ i, x i ≠ (⌊x i⌋ : ℝ) := by
  have h : ∀ i : Fin d, ∀ k : ℤ,
      ∀ᵐ x : Point d ∂volume, x i ≠ (k : ℝ) := by
    intro i k
    exact Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℝ)) i (k : ℝ)
  have hall : ∀ᵐ x : Point d ∂volume, ∀ i, ∀ k : ℤ, x i ≠ (k : ℝ) :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))
  filter_upwards [hall] with x hx i
  exact hx i ⌊x i⌋

/-- Corner polynomials agree with the interpolant also on cube faces;
independent lattice input to `lm:Bus54`. -/
theorem interp_eq_cubePolynomial_closed {d : ℕ} (g : Lattice d → ℝ)
    (z : Lattice d) (x : Point d)
    (hx : ∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ (z i : ℝ) + 1) :
    multilinearInterpolation g x = cubePolynomial g z x := by
  classical
  -- Flip precisely the corner bits at upper faces.
  let E : (Fin d → Bool) ≃ (Fin d → Bool) :=
    Equiv.piCongrRight (fun i =>
      if x i = (z i : ℝ) + 1 then Equiv.boolNot else Equiv.refl Bool)
  have hE (b : Fin d → Bool) (i : Fin d) :
      E b i = if x i = (z i : ℝ) + 1 then !(b i) else b i := by
    simp only [E, Equiv.piCongrRight_apply, Pi.map_apply]
    split_ifs <;> rfl
  have hf (i : Fin d) :
      ⌊x i⌋ = if x i = (z i : ℝ) + 1 then z i + 1 else z i := by
    split_ifs with hi
    · rw [hi, ← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
    · exact Int.floor_eq_iff.mpr ⟨(hx i).1, lt_of_le_of_ne (hx i).2 hi⟩
  have hw (b : Fin d → Bool) :
      weight x (E b) =
        ∏ i, if b i then x i - (z i : ℝ) else 1 - (x i - (z i : ℝ)) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [hE, fraction, hf]
    by_cases hi : x i = (z i : ℝ) + 1
    · simp [hi, Int.cast_add, Int.cast_one]
      cases b i <;> norm_num
    · simp only [hi, ite_false]
  unfold multilinearInterpolation cubePolynomial
  rw [← E.sum_comp (fun b => weight x b * g (corner x b))]
  apply Finset.sum_congr rfl
  intro b _
  rw [hw]
  by_cases hb : ∀ i, x i = (z i : ℝ) + 1 → b i = true
  · congr 2
    funext i
    unfold corner
    rw [hE, hf]
    by_cases hi : x i = (z i : ℝ) + 1
    · simp [hi, hb i hi]
    · simp only [hi, ite_false]
  · obtain ⟨i, hbi⟩ := not_forall.mp hb
    obtain ⟨hi, hbi⟩ := not_imp.mp hbi
    have hbit : b i = false := by
      cases h : b i
      · rfl
      · exact False.elim (hbi h)
    have hz : (∏ j, if b j then x j - (z j : ℝ)
        else 1 - (x j - (z j : ℝ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hbit, hi])
    rw [hz, zero_mul, zero_mul]

/-- The closed unit lattice cubes are locally finite;
independent lattice input to `lm:Bus54`. -/
theorem locallyFinite_lattice_cubes (d : ℕ) :
    LocallyFinite (fun z : Lattice d =>
      {x : Point d | ∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ (z i : ℝ) + 1}) := by
  intro x
  let U : Set (Point d) := {y | ∀ i, x i - 1 < y i ∧ y i < x i + 1}
  have hU : U ∈ 𝓝 x := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by linarith : x i - 1 < x i) (by linarith : x i < x i + 1))
  refine ⟨U, hU, ?_⟩
  apply (Set.finite_Icc (fun i => ⌊x i⌋ - 2) (fun i => ⌊x i⌋ + 2)).subset
  rintro z ⟨y, hy, hyU⟩
  constructor
  · intro i
    have hf := Int.floor_le (x i)
    have h : ((⌊x i⌋ - 2 : ℤ) : ℝ) ≤ (z i : ℝ) := by
      push_cast
      linarith [(hy i).2, (hyU i).1]
    exact_mod_cast h
  · intro i
    have hf := Int.lt_floor_add_one (x i)
    have h : (z i : ℝ) ≤ ((⌊x i⌋ + 2 : ℤ) : ℝ) := by
      push_cast
      linarith [(hy i).1, (hyU i).2]
    exact_mod_cast h

/-- The interpolant is continuous, including across cube faces;
independent lattice input to `lm:Bus54`. -/
theorem continuous_interp {d : ℕ} (g : Lattice d → ℝ) :
    Continuous (multilinearInterpolation g) := by
  -- Glue the continuous corner polynomials on the closed cube cover.
  apply (locallyFinite_lattice_cubes d).continuous
  · apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨(fun i => ⌊x i⌋),
      fun i => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩
  · intro z
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i =>
      (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const))
  · intro z
    apply (differentiable_cubePolynomial g z).continuous.continuousOn.congr
    intro x hx
    exact interp_eq_cubePolynomial_closed g z x hx

/-- Differentiating a corner weight removes its coordinate factor;
independent lattice input to `lm:Bus54`. -/
theorem fderiv_cubeWeight {d : ℕ} (z : Lattice d) (b : Fin d → Bool)
    (x : Point d) (i : Fin d) :
    fderiv ℝ (fun y : Point d =>
      ∏ j, if b j then y j - (z j : ℝ) else 1 - (y j - (z j : ℝ))) x
      (Pi.single i 1) =
      (∏ j ∈ Finset.univ.erase i,
        if b j then x j - (z j : ℝ) else 1 - (x j - (z j : ℝ))) *
        (if b i then 1 else -1) := by
  classical
  have h (j : Fin d) :
      HasFDerivAt (fun y : Point d =>
        if b j then y j - (z j : ℝ) else 1 - (y j - (z j : ℝ)))
        (if b j then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j
          else -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) x := by
    cases hb : b j
    · simpa only [hb, Bool.false_eq_true, ite_false]
        using ((hasFDerivAt_apply (𝕜 := ℝ) j x).sub_const (z j : ℝ)).const_sub 1
    · simpa only [hb, ite_true]
        using (hasFDerivAt_apply (𝕜 := ℝ) j x).sub_const (z j : ℝ)
  rw [(HasFDerivAt.finsetProd (fun j (_ : j ∈ Finset.univ) => h j)).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · cases b i <;> simp
  · intro j _ hji
    cases b j <;> simp [hji]
  · simp

/-- The derivative of a cube polynomial is the signed corner sum;
independent lattice input to `lm:Bus54`. -/
theorem fderiv_cubePolynomial {d : ℕ} (g : Lattice d → ℝ)
    (z : Lattice d) (x : Point d) (i : Fin d) :
    fderiv ℝ (cubePolynomial g z) x (Pi.single i 1) =
      ∑ b : Fin d → Bool,
        ((∏ j ∈ Finset.univ.erase i,
          if b j then x j - (z j : ℝ) else 1 - (x j - (z j : ℝ))) *
          (if b i then 1 else -1)) *
          g (fun j => z j + if b j then 1 else 0) := by
  classical
  have hd (b : Fin d → Bool) : DifferentiableAt ℝ
      (fun y : Point d => ∏ j, if b j then y j - (z j : ℝ)
        else 1 - (y j - (z j : ℝ))) x := by
    apply HasFDerivAt.differentiableAt
    apply HasFDerivAt.finsetProd
    intro j _
    apply DifferentiableAt.hasFDerivAt
    cases b j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have ht (b : Fin d → Bool) : DifferentiableAt ℝ
      (fun y : Point d => (∏ j, if b j then y j - (z j : ℝ)
        else 1 - (y j - (z j : ℝ))) *
        g (fun j => z j + if b j then 1 else 0)) x := by
    simpa only [Pi.mul_apply] using (hd b).mul_const
      (g (fun j => z j + if b j then 1 else 0))
  unfold cubePolynomial
  rw [fderiv_fun_sum (fun b (_ : b ∈ Finset.univ) => ht b)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [fderiv_mul_const (hd b)]
  simp only [smul_apply, smul_eq_mul, fderiv_cubeWeight]
  ring

/-- Pair opposite corners to express the derivative using lattice edges;
independent lattice input to `lm:Bus54`. -/
theorem signed_corner_sum_eq_gradient {d : ℕ} (g : Lattice d → ℝ)
    (x : Point d) (i : Fin d) :
    (∑ b : Fin d → Bool,
      ((∏ j ∈ Finset.univ.erase i,
        if b j then fraction x j else 1 - fraction x j) *
        (if b i then 1 else -1)) * g (corner x b)) = gradient g x i := by
  classical
  let B (b : Fin d → Bool) :=
    ∏ j ∈ Finset.univ.erase i, if b j then fraction x j else 1 - fraction x j
  let E : (Fin d → Bool) ≃ (Fin d → Bool) :=
    Equiv.piCongrRight (fun j => if j = i then Equiv.boolNot else Equiv.refl Bool)
  have hE (b : Fin d → Bool) (j : Fin d) :
      E b j = if j = i then !(b j) else b j := by
    simp only [E, Equiv.piCongrRight_apply, Pi.map_apply]
    split_ifs <;> rfl
  have hB (b : Fin d → Bool) : B (E b) = B b := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [hE, ite_eq_right (Finset.ne_of_mem_erase hj)]
  have hcorner (b : Fin d → Bool) (hb : b i = false) :
      corner x (E b) = corner x b + latticeBasis i := by
    funext j
    unfold corner latticeBasis
    rw [hE]
    by_cases hj : j = i
    · subst j
      simp [hb]
    · simp [hj]
  have hpositive :
      (∑ b : Fin d → Bool, if b i then B b * g (corner x b) else 0) =
        ∑ b : Fin d → Bool, if b i then 0 else B b * g (corner x (E b)) := by
    rw [← E.sum_comp (fun b => if b i then B b * g (corner x b) else 0)]
    apply Finset.sum_congr rfl
    intro b _
    rw [hE, hB]
    cases b i <;> simp
  change (∑ b : Fin d → Bool,
    (B b * (if b i then 1 else -1)) * g (corner x b)) = _
  calc
    _ = (∑ b : Fin d → Bool, if b i then B b * g (corner x b) else 0) -
        ∑ b : Fin d → Bool, if b i then 0 else B b * g (corner x b) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b _
      cases b i <;> simp
    _ = _ := by
      rw [hpositive, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b _
      cases hb : b i
      · simp only [Bool.false_eq_true, ite_false, edgeDifference, hcorner b hb]
        change B b * g (corner x b + latticeBasis i) - B b * g (corner x b) =
          B b * (g (corner x b + latticeBasis i) - g (corner x b))
        ring
      · simp only [ite_true, sub_self]

/-- The prescribed gradient is the coordinate derivative off cube faces;
independent lattice input to `lm:Bus54`. -/
theorem fderiv_interp {d : ℕ} (g : Lattice d → ℝ) (x : Point d)
    (hx : ∀ i, x i ≠ (⌊x i⌋ : ℝ)) (i : Fin d) :
    fderiv ℝ (multilinearInterpolation g) x (Pi.single i 1) = gradient g x i := by
  -- Use the local polynomial, then pair its opposite corners.
  rw [(interp_eventuallyEq_cubePolynomial g x hx).fderiv_eq, fderiv_cubePolynomial]
  exact signed_corner_sum_eq_gradient g x i

/-- The multilinear interpolant is continuous, agrees with lattice data, and
has the stated gradient almost everywhere; independent lattice input to `lm:Bus54`. -/
theorem interpolation_regular (d : ℕ) (g : Lattice d → ℝ) :
    Continuous (multilinearInterpolation g) ∧
    (∀ z, multilinearInterpolation g (latticeCast z) = g z) ∧
    ∀ᵐ x : Point d ∂volume,
      DifferentiableAt ℝ (multilinearInterpolation g) x ∧
      ∀ i, fderiv ℝ (multilinearInterpolation g) x (Pi.single i 1) = gradient g x i := by
  refine ⟨continuous_interp g, interp_castL g, ?_⟩
  filter_upwards [ae_not_on_cube_faces d] with x hx
  exact ⟨differentiableAt_interp g x hx, fderiv_interp g x hx⟩

end ErgodicTheory.Shape
