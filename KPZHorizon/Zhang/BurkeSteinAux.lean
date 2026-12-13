module

public import KPZHorizon.Zhang.BurkeFreeEnergy

@[expose] public section

/-!
# Corner tests in vertex coordinates

The logarithmic vertical pullback used in Z, `eq:corner-vertices`, has a
bounded gradient because compact support controls both the ordinary test
derivative and the product of the vertical variable with its derivative.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang.BurkeLayer

/-- Linear horizontal coordinates and the exponential vertical coordinate
give the bounded-gradient vertex test in Z, `eq:corner-vertices` (ZH-E2). -/
theorem corner_pullback_regular {n p m : ℕ} (test : CornerTest p m) (β : ℝ)
    (L : (Fin n → ℝ) →L[ℝ] ((Fin p → ℝ) × (Fin m → ℝ)))
    (v : (Fin n → ℝ) →L[ℝ] ℝ) :
    ContDiff ℝ 1 (fun z => test.val (L z, Real.exp (β * v z))) ∧
      ∃ B : ℝ, ∀ z, ‖fderiv ℝ (fun w => test.val (L w, Real.exp (β * v w))) z‖ ≤ B := by
  have hcL : ContDiff ℝ 1 L := L.contDiff
  have hcv : ContDiff ℝ 1 v := v.contDiff
  have hc : ContDiff ℝ 1 (fun z => test.val (L z, Real.exp (β * v z))) :=
    test.property.1.comp (hcL.prodMk ((contDiff_const.mul hcv).exp))
  obtain ⟨C, hC⟩ := (test.property.2.1.fderiv ℝ).exists_bound_of_continuous
    (test.property.1.continuous_fderiv (by norm_num))
  obtain ⟨D, hD⟩ := corner_vertical_derivative_bound_provider test β
  have hCpos : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hDpos : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  let B := C * ‖L‖ + D * ‖v‖
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hCpos (norm_nonneg _)) (mul_nonneg hDpos (norm_nonneg _))
  refine ⟨hc, B, fun z => ?_⟩
  -- Differentiate the linear coordinates and then the exponential coordinate.
  have he := ((v.hasFDerivAt (x := z)).const_mul β).exp
  have hd := (test.property.1.differentiable one_ne_zero (L z, Real.exp (β * v z))).hasFDerivAt.comp z
    (L.hasFDerivAt.prodMk he)
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro h
  let q := (L z, Real.exp (β * v z))
  change ‖fderiv ℝ test.val q (L h, Real.exp (β * v z) * (β * v h))‖ ≤ B * ‖h‖
  -- Separate the horizontal insertion from βg times the vertical derivative.
  have hsplit : (L h, Real.exp (β * v z) * (β * v h)) =
      (L h, 0) + (Real.exp (β * v z) * (β * v h)) • (((0, 0), 1) : ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ) := by
    rw [← Prod.zero_eq_mk]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add, add_zero, smul_eq_mul, mul_one]
  rw [hsplit, map_add, map_smul]
  have hfirst : ‖fderiv ℝ test.val q (L h, 0)‖ ≤ C * ‖L‖ * ‖h‖ := by
    calc
      _ ≤ ‖fderiv ℝ test.val q‖ * ‖(L h, (0 : ℝ))‖ := (fderiv ℝ test.val q).le_opNorm _
      _ = ‖fderiv ℝ test.val q‖ * ‖L h‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      _ ≤ C * (‖L‖ * ‖h‖) := mul_le_mul (hC q) (L.le_opNorm h) (norm_nonneg _) hCpos
      _ = C * ‖L‖ * ‖h‖ := (mul_assoc _ _ _).symm
  have hsecond : ‖(Real.exp (β * v z) * (β * v h)) •
      fderiv ℝ test.val q (((0, 0), 1) : ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ)‖ ≤ D * ‖v‖ * ‖h‖ := by
    have hscalar : (Real.exp (β * v z) * (β * v h)) •
        fderiv ℝ test.val q (((0, 0), 1) : ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ) =
        (v h) * (β * q.2 * cornerVerticalPartial test q) := by
      simp only [smul_eq_mul, cornerVerticalPartial, q]
      ring
    rw [hscalar, Real.norm_eq_abs, abs_mul]
    have hv : |v h| ≤ ‖v‖ * ‖h‖ := by simpa only [Real.norm_eq_abs] using v.le_opNorm h
    calc
      _ ≤ (‖v‖ * ‖h‖) * D := mul_le_mul hv (hD q) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = D * ‖v‖ * ‖h‖ := by ring
  exact (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by dsimp only [B]; ring))

end KPZHorizon.Zhang.BurkeLayer

namespace KPZHorizon.Zhang.GAMMA

/-! The vertex list retains repeated endpoints. Each repeated occurrence is
a separate coordinate of the test, so the chain rule still gives the source's
vertex contractions. -/

/-- Vertex indices for the two upper endpoints, the corner, and the lower
mesh in Z, `eq:corner-vertices`. -/
abbrev Vertices (p m : ℕ) := Fin (p + (p + (1 + (m + 1))))

/-- The upper endpoint on the first side of an increment; Z,
`eq:upper-path-variables`. -/
def leftVertex {p m : ℕ} (r : Fin p) : Vertices p m :=
  r.castAdd (p + (1 + (m + 1)))

/-- The upper endpoint on the other side of an increment; Z,
`eq:upper-path-variables`. -/
def rightVertex {p m : ℕ} (r : Fin p) : Vertices p m :=
  Fin.natAdd p (r.castAdd (1 + (m + 1)))

/-- The terminal vertex at the corner; Z, `eq:corner-vertices`. -/
def topVertex (p m : ℕ) : Vertices p m :=
  Fin.natAdd p (Fin.natAdd p ((0 : Fin 1).castAdd (m + 1)))

/-- A lower mesh vertex; Z, `eq:corner-vertices`. -/
def bottomVertex {p m : ℕ} (j : Fin (m + 1)) : Vertices p m :=
  Fin.natAdd p (Fin.natAdd p (Fin.natAdd 1 j))

/-- The spatial marks of the corner vertex list; Z, `eq:corner-vertices`. -/
def vertexPoints {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0) (a : Fin (m + 1) → ℝ) :
    Vertices p m → ℝ :=
  Fin.append (fun r => c - s r) (Fin.append (fun r => c - t r)
    (Fin.append (fun _ : Fin 1 => c) a))

/-- The starting levels of the corner vertices; Z, `eq:corner-vertices`. -/
def vertexLevels (p m : ℕ) : Vertices p m → Fin 2 :=
  Fin.append (fun _ => 1) (Fin.append (fun _ => 1)
    (Fin.append (fun _ : Fin 1 => 1) (fun _ => 0)))

/-- The horizontal differences of vertex values; Z, `eq:corner-vertices`. -/
noncomputable def horizontalMap (p m : ℕ) :
    (Vertices p m → ℝ) →L[ℝ] ((Fin p → ℝ) × (Fin m → ℝ)) :=
  (ContinuousLinearMap.pi fun r => (ContinuousLinearMap.proj (leftVertex (m := m) r) :
    (Vertices p m → ℝ) →L[ℝ] ℝ) -
    ContinuousLinearMap.proj (rightVertex r)).prod
      (ContinuousLinearMap.pi fun j => (ContinuousLinearMap.proj (bottomVertex (p := p) j.succ) :
        (Vertices p m → ℝ) →L[ℝ] ℝ) -
        ContinuousLinearMap.proj (bottomVertex j.castSucc))

/-- The vertical difference of vertex values; Z, `eq:corner-vertices`. -/
noncomputable def verticalMap (p m : ℕ) : (Vertices p m → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (topVertex p m) : (Vertices p m → ℝ) →L[ℝ] ℝ) -
    ContinuousLinearMap.proj (bottomVertex 0)

/-- The actual bounded-gradient corner pullback; Z, `eq:corner-vertices`. -/
noncomputable def vertexTest {p m : ℕ} (b : ℝ) (test : CornerTest p m) :
    BoundedGradientTest (p + (p + (1 + (m + 1)))) :=
  ⟨fun v => test.val (horizontalMap p m v, Real.exp (b * verticalMap p m v)),
    BurkeLayer.corner_pullback_regular test b (horizontalMap p m) (verticalMap p m)⟩

/-- Summing coordinate derivatives against coefficients is the derivative
in that direction; Z, `eq:total-derivative-zero`, `eq:corner-telescoping`. -/
theorem vertex_contraction {p m : ℕ} (b : ℝ) (test : CornerTest p m)
    (v w : Vertices p m → ℝ) :
    (∑ j, testPartial (vertexTest b test) j v * w j) =
      fderiv ℝ test.val (horizontalMap p m v, Real.exp (b * verticalMap p m v))
        (horizontalMap p m w, b * Real.exp (b * verticalMap p m v) * verticalMap p m w) := by
  have hs : (∑ j, w j • Pi.single j (1 : ℝ)) = w := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hd := ((test.property.1.differentiable one_ne_zero _).hasFDerivAt.comp v
    ((horizontalMap p m).hasFDerivAt.prodMk
      ((((verticalMap p m).hasFDerivAt).const_mul b).exp))).fderiv
  calc
    _ = fderiv ℝ (vertexTest b test).val v (∑ j, w j • Pi.single j 1) := by
      simp only [map_sum, map_smul, smul_eq_mul, testPartial]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = _ := by
      rw [hs]
      change fderiv ℝ (test.val ∘ fun u =>
        (horizontalMap p m u, Real.exp (b * verticalMap p m u))) v w = _
      rw [hd]
      apply congrArg (fderiv ℝ test.val _)
      change (horizontalMap p m w, Real.exp (b * verticalMap p m v) * (b * verticalMap p m w)) = _
      refine Prod.ext ?_ ?_
      · rfl
      · dsimp only
        ring

/-- A common shift of every vertex; Z, `eq:total-derivative-zero`. -/
def commonShift (p m : ℕ) : Vertices p m → ℝ := fun _ => 1

/-- Shift through the lower endpoint of one horizontal increment;
Z, `eq:horizontal-telescoping`. -/
noncomputable def horizontalPrefixShift {p m : ℕ} (j : Fin m) : Vertices p m → ℝ :=
  ∑ r ∈ Finset.Iic (bottomVertex (p := p) j.castSucc), Pi.single r 1

/-- Shift all upper vertices, stopping before the lower corner;
Z, `eq:vertical-telescoping`. -/
noncomputable def verticalPrefixShift (p m : ℕ) : Vertices p m → ℝ :=
  ∑ r ∈ Finset.Iio (bottomVertex (p := p) (0 : Fin (m + 1))), Pi.single r 1

/-- A vertex shift is the indicator of its index set;
Z, `eq:horizontal-telescoping` and `eq:vertical-telescoping`. -/
theorem vertex_indicator {p m : ℕ} (S : Finset (Vertices p m)) :
    (∑ r ∈ S, Pi.single r (1 : ℝ)) = fun r => if r ∈ S then 1 else 0 := by
  classical
  funext r
  simp only [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]

/-- Common shifts leave every difference fixed; Z, `eq:total-derivative-zero`. -/
theorem common_maps (p m : ℕ) :
    horizontalMap p m (commonShift p m) = 0 ∧ verticalMap p m (commonShift p m) = 0 := by
  constructor
  · apply Prod.ext <;> funext i <;> simp [horizontalMap, commonShift]
  · simp [verticalMap, commonShift]

/-- The horizontal prefix changes just the selected lower increment;
Z, `eq:horizontal-telescoping`. -/
theorem horizontal_prefix_maps {p m : ℕ} (j : Fin m) :
    horizontalMap p m (horizontalPrefixShift (p := p) j) = (0, -Pi.single j 1) ∧
    verticalMap p m (horizontalPrefixShift (p := p) j) = 0 := by
  classical
  simp only [horizontalPrefixShift, vertex_indicator]
  constructor
  · apply Prod.ext
    · ext r
      simp [horizontalMap, leftVertex, rightVertex, bottomVertex, Fin.le_iff_val_le_val,
        -Fin.val_fin_le]
      split_ifs <;> norm_num <;> omega
    · ext i
      simp only [horizontalMap, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
        sub_apply, ContinuousLinearMap.proj_apply, Finset.mem_Iic, bottomVertex,
        Fin.le_iff_val_le_val, Fin.val_natAdd, Fin.val_succ, Fin.val_castSucc,
        Pi.neg_apply, Pi.single_apply]
      split_ifs <;> simp_all only [Fin.ext_iff] <;> norm_num <;> omega
  · simp [verticalMap, topVertex, bottomVertex, Fin.le_iff_val_le_val, -Fin.val_fin_le]

/-- The vertical prefix changes only the vertical difference by one;
Z, `eq:vertical-telescoping`. -/
theorem vertical_prefix_maps (p m : ℕ) :
    horizontalMap p m (verticalPrefixShift p m) = 0 ∧
    verticalMap p m (verticalPrefixShift p m) = 1 := by
  simp only [verticalPrefixShift, vertex_indicator]
  constructor
  · apply Prod.ext
    · ext i
      simp [horizontalMap, leftVertex, rightVertex, bottomVertex, Fin.lt_def, -Fin.val_fin_lt]
      split_ifs <;> norm_num
      omega
    · ext i
      simp [horizontalMap, bottomVertex, Fin.lt_def, -Fin.val_fin_lt]
  · simp [verticalMap, topVertex, bottomVertex, Fin.lt_def, -Fin.val_fin_lt]

/-- The common and horizontal prefix derivative sums are the source's
first two shift identities; Z, `eq:total-derivative-zero`, `eq:horizontal-telescoping`. -/
theorem vertex_derivative_sums {p m : ℕ} (test : CornerTest p m) (b : ℝ)
    (v : Vertices p m → ℝ) (j : Fin m) :
    (∑ r, testPartial (vertexTest b test) r v) = 0 ∧
    -(∑ r ∈ Finset.Iic (bottomVertex (p := p) j.castSucc),
      testPartial (vertexTest b test) r v) =
      cornerHorizontalPartial test j (horizontalMap p m v, Real.exp (b * verticalMap p m v)) := by
  classical
  have hc := vertex_contraction b test v (commonShift p m)
  have hp := vertex_contraction b test v (horizontalPrefixShift (p := p) j)
  rw [(common_maps p m).1, (common_maps p m).2] at hc
  rw [(horizontal_prefix_maps (p := p) j).1, (horizontal_prefix_maps (p := p) j).2] at hp
  simp only [commonShift, mul_one, mul_zero] at hc
  change (∑ r, testPartial (vertexTest b test) r v) = fderiv ℝ test.val _ 0 at hc
  rw [map_zero] at hc
  simp only [horizontalPrefixShift, vertex_indicator, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hp
  have he : (((0, -Pi.single j 1), (0 : ℝ)) :
      ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ) = -((0, Pi.single j 1), 0) := by
    simp only [Prod.neg_mk, neg_zero]
  rw [he, map_neg] at hp
  exact ⟨hc, by rw [hp, neg_neg]; rfl⟩

/-- The vertical prefix sum differentiates the exponential ratio;
Z, `eq:vertical-telescoping`. -/
theorem vertex_vertical_sum {p m : ℕ} (b : ℝ) (test : CornerTest p m)
    (v : Vertices p m → ℝ) :
    (∑ r ∈ Finset.Iio (bottomVertex (p := p) (0 : Fin (m + 1))),
      testPartial (vertexTest b test) r v) =
      b * Real.exp (b * verticalMap p m v) *
        cornerVerticalPartial test (horizontalMap p m v, Real.exp (b * verticalMap p m v)) := by
  classical
  have hv := vertex_contraction b test v (verticalPrefixShift p m)
  rw [(vertical_prefix_maps p m).1, (vertical_prefix_maps p m).2] at hv
  simp only [verticalPrefixShift, vertex_indicator, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hv
  rw [show ((0, b * Real.exp (b * verticalMap p m v)) :
      ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ) =
      (b * Real.exp (b * verticalMap p m v)) • ((0, 0), 1) by
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.zero_eq_mk], map_smul] at hv
  exact hv

/-- At the lower corner the two prefix shifts give both half-weight
contractions; Z, `eq:corner-derivative`, `eq:corner-telescoping`. -/
theorem corner_half_contractions {p m : ℕ} (b : ℝ) (test : CornerTest p (m + 1))
    (v : Vertices p (m + 1) → ℝ) :
    (1 / 2 : ℝ) * testPartial (vertexTest b test) (bottomVertex 0) v =
      -(b / 2) * Real.exp (b * verticalMap p (m + 1) v) *
        cornerVerticalPartial test (horizontalMap p (m + 1) v, Real.exp (b * verticalMap p (m + 1) v)) -
      (1 / 2) * cornerHorizontalPartial test 0
        (horizontalMap p (m + 1) v, Real.exp (b * verticalMap p (m + 1) v)) ∧
    -(∑ r ∈ Finset.Iio (bottomVertex (p := p) (0 : Fin (m + 2))),
      testPartial (vertexTest b test) r v) -
      (1 / 2 : ℝ) * testPartial (vertexTest b test) (bottomVertex 0) v =
      -(b / 2) * Real.exp (b * verticalMap p (m + 1) v) *
        cornerVerticalPartial test (horizontalMap p (m + 1) v, Real.exp (b * verticalMap p (m + 1) v)) +
      (1 / 2) * cornerHorizontalPartial test 0
        (horizontalMap p (m + 1) v, Real.exp (b * verticalMap p (m + 1) v)) := by
  exact vertex_corner_contractions _ (bottomVertex 0) b _ _ _
    (vertex_vertical_sum b test v) (vertex_derivative_sums test b v 0).2

/-- The three constant blocks of the corner contractions; Z,
`eq:corner-diagonal-identity`, `eq:white-noise-identity`. -/
def cornerCoefficients (p m : ℕ) (A B C : ℝ) : Vertices p (m + 1) → ℝ :=
  Fin.append (fun _ => A) (Fin.append (fun _ => A)
    (Fin.append (fun _ : Fin 1 => A) (Fin.cons B (fun _ => C))))

/-- The two prefix shifts produce the vertical and first horizontal
derivatives; Z, `eq:corner-derivative`, `eq:corner-telescoping`. -/
theorem corner_contraction {p m : ℕ} (b : ℝ) (test : CornerTest p (m + 1))
    (v : Vertices p (m + 1) → ℝ) (A B C : ℝ) :
    (∑ j, testPartial (vertexTest b test) j v * cornerCoefficients p m A B C j) =
      b * Real.exp (b * verticalMap p (m + 1) v) * (A - B) *
        cornerVerticalPartial test (horizontalMap p (m + 1) v,
          Real.exp (b * verticalMap p (m + 1) v)) +
      (C - B) * cornerHorizontalPartial test 0 (horizontalMap p (m + 1) v,
        Real.exp (b * verticalMap p (m + 1) v)) := by
  classical
  let d := fun r => testPartial (vertexTest b test) r v
  let ℓ := bottomVertex (p := p) (0 : Fin (m + 2))
  -- Split the coefficients at the two source prefixes, retaining the corner occurrence.
  have hcoeff (r : Vertices p (m + 1)) : cornerCoefficients p m A B C r =
      C + (A - C) * (if r ∈ Finset.Iio ℓ then 1 else 0) +
        (B - C) * (if r = ℓ then 1 else 0) := by
    refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_)
      (Fin.addCases (fun i => ?_) (fun i => ?_))) r
    · simp only [cornerCoefficients, Fin.append_left,
        ℓ, bottomVertex, Finset.mem_Iio, Fin.lt_def, Fin.ext_iff,
        Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero]
      split_ifs <;> ring_nf <;> omega
    · simp only [cornerCoefficients, Fin.append_left, Fin.append_right,
        ℓ, bottomVertex, Finset.mem_Iio, Fin.lt_def, Fin.ext_iff,
        Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero]
      split_ifs <;> ring_nf <;> omega
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp only [cornerCoefficients, Fin.append_left, Fin.append_right,
        ℓ, bottomVertex, Finset.mem_Iio, Fin.lt_def, Fin.ext_iff,
        Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero]
      split_ifs <;> ring_nf <;> omega
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [cornerCoefficients, ℓ, bottomVertex]
      · simp only [cornerCoefficients, Fin.append_right,
          Fin.cons_succ, ℓ, bottomVertex, Finset.mem_Iio, Fin.lt_def, Fin.ext_iff,
          Fin.val_natAdd, Fin.val_zero, Fin.val_succ]
        split_ifs <;> ring_nf <;> omega
  have hsum : (∑ r, d r * cornerCoefficients p m A B C r) =
      (∑ r, d r) * C + (∑ r ∈ Finset.Iio ℓ, d r) * (A - C) + d ℓ * (B - C) := by
    simp_rw [hcoeff, mul_add]
    simp only [Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ← Finset.sum_mul,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
  -- The common shift cancels; the vertical and horizontal shifts give the two half weights.
  have htotal := (vertex_derivative_sums test b v 0).1
  have hvertical := vertex_vertical_sum b test v
  have hhalf := (corner_half_contractions b test v).1
  have hcorner : d ℓ =
      -b * Real.exp (b * verticalMap p (m + 1) v) *
        cornerVerticalPartial test (horizontalMap p (m + 1) v, Real.exp (b * verticalMap p (m + 1) v)) -
      cornerHorizontalPartial test 0
        (horizontalMap p (m + 1) v, Real.exp (b * verticalMap p (m + 1) v)) := by
    dsimp only [d, ℓ]
    linarith only [hhalf]
  change (∑ r, d r * cornerCoefficients p m A B C r) = _
  rw [hsum, htotal, hvertical, hcorner]
  ring

/-- The vertical vertex difference gives the actual partition-function
ratio, with its positive denominator; Z, `eq:vertical`. -/
theorem vertex_vertical_eq {β : PositiveReal} {φ : RealMollifier}
    {p m : ℕ} (M : Model β φ.toFun) (ε : ℝ≥0) (c : ℝ)
    (s t : Fin p → ℝ≥0) (a : Fin (m + 1) → ℝ) (ha0 : a 0 = c) :
    Real.exp (β.val * verticalMap p m
      (freeEnergyVector M ε (vertexPoints c s t a) (vertexLevels p m))) = G M ε c := by
  rw [(vertical_ratio_provider M ε c).2.1]
  simp [verticalMap, topVertex, bottomVertex, freeEnergyVector, vertexPoints,
    vertexLevels, ha0, V]

/-- At scale zero the vertex pullback has exactly the approved corner
arguments; Z, `eq:corner-vertices`. -/
theorem vertex_corner_eq {β : PositiveReal} {φ : RealMollifier}
    {p m : ℕ} (M : Model β φ.toFun) (c : ℝ)
    (s t : Fin p → ℝ≥0) (a : Fin (m + 1) → ℝ) (ha0 : a 0 = c) :
    (horizontalMap p m (freeEnergyVector M 0 (vertexPoints c s t a) (vertexLevels p m)),
      Real.exp (β.val * verticalMap p m
        (freeEnergyVector M 0 (vertexPoints c s t a) (vertexLevels p m)))) =
      cornerVariables M c s t a := by
  rw [vertex_vertical_eq M 0 c s t a ha0]
  refine Prod.ext ?_ rfl
  apply Prod.ext
  · ext r
    simp [horizontalMap, leftVertex, rightVertex, freeEnergyVector, vertexPoints,
      vertexLevels, cornerVariables, upperVariables, topProcess,
      (terminal_level_provider M 0 (c - s r)).2.1,
      (terminal_level_provider M 0 (c - t r)).2.1, environment]
  · ext j
    simp [horizontalMap, bottomVertex, freeEnergyVector, vertexPoints, vertexLevels,
      cornerVariables, lowerVariables]

end KPZHorizon.Zhang.GAMMA
