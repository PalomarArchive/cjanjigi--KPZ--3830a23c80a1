module

public import KPZHorizon.Zhang.BurkeSteinAux
public import GaussianAnalysis.Characterization.SteinTools
public import PathLaws.Probability.ScalarLaws
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Vertex coordinates for the horizontal corner identity

The pullback, common shift, and prefix shift in Z,
`eq:corner-vertices`, `eq:total-derivative-zero`, and
`eq:horizontal-telescoping`, at terminal level one.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang.GAUSS

/-- The marked spatial vertices for Z `eq:corner-vertices`, with lower
vertices first and the upper interval endpoints and corner last. -/
def vertices {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0) (a : Fin (m + 1) → ℝ) :
    Fin ((m + 1) + (p + (p + 1))) → ℝ :=
  Fin.append a (Fin.append (fun r => c - s r) (Fin.snoc (fun r => c - t r) c))

/-- The levels of the vertices in Z `eq:corner-vertices`. -/
def levels (p m : ℕ) : Fin ((m + 1) + (p + (p + 1))) → Fin 2 :=
  Fin.append (fun _ => 0) (fun _ => 1)

/-- The Gaussian list permutes the common list: lower vertices first,
then left endpoints, right endpoints, and the top corner. Repeated marks
remain distinct indices; Z, `eq:corner-vertices`. -/
def vertexEquiv (p m : ℕ) : Fin ((m + 1) + (p + (p + 1))) ≃ GAMMA.Vertices p m where
  toFun := Fin.append GAMMA.bottomVertex
    (Fin.append GAMMA.leftVertex (Fin.snoc GAMMA.rightVertex (GAMMA.topVertex p m)))
  invFun := Fin.append (fun r => Fin.natAdd (m + 1) (r.castAdd (p + 1)))
    (Fin.append (fun r => Fin.natAdd (m + 1) (Fin.natAdd p r.castSucc))
      (Fin.append (fun _ : Fin 1 => Fin.natAdd (m + 1) (Fin.natAdd p (Fin.last p)))
        (fun j => j.castAdd (p + (p + 1)))))
  left_inv r := by
    refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_) (fun i => ?_)) r
    · simp only [Fin.append_left, Fin.append_right, GAMMA.bottomVertex]
    · simp only [Fin.append_left, Fin.append_right, GAMMA.leftVertex]
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.append_left, Fin.append_right, Fin.snoc_last, GAMMA.topVertex]
      · simp only [Fin.append_left, Fin.append_right, Fin.snoc_castSucc, GAMMA.rightVertex]
  right_inv r := by
    refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_)
      (Fin.addCases (fun i => ?_) (fun i => ?_))) r
    · simp only [Fin.append_left, Fin.append_right, GAMMA.leftVertex]
    · simp only [Fin.append_left, Fin.append_right, Fin.snoc_castSucc, GAMMA.rightVertex]
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp only [Fin.append_left, Fin.append_right, Fin.snoc_last, GAMMA.topVertex]
    · simp only [Fin.append_left, Fin.append_right, GAMMA.bottomVertex]

/-- Lower occurrences go to the named lower vertices; Z, `eq:corner-vertices`. -/
@[simp] theorem vertexEquiv_bottom {p m : ℕ} (j : Fin (m + 1)) :
    vertexEquiv p m (j.castAdd (p + (p + 1))) = GAMMA.bottomVertex j := by
  simp only [vertexEquiv, Equiv.coe_fn_mk, Fin.append_left]

/-- First upper endpoints go to the named left vertices; Z, `eq:corner-vertices`. -/
@[simp] theorem vertexEquiv_left {p m : ℕ} (r : Fin p) :
    vertexEquiv p m (Fin.natAdd (m + 1) (r.castAdd (p + 1))) = GAMMA.leftVertex r := by
  simp only [vertexEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right]

/-- Second upper endpoints go to the named right vertices; Z, `eq:corner-vertices`. -/
@[simp] theorem vertexEquiv_right {p m : ℕ} (r : Fin p) :
    vertexEquiv p m (Fin.natAdd (m + 1) (Fin.natAdd p r.castSucc)) = GAMMA.rightVertex r := by
  simp only [vertexEquiv, Equiv.coe_fn_mk, Fin.append_right, Fin.snoc_castSucc]

/-- The last upper occurrence goes to the top corner; Z, `eq:corner-vertices`. -/
@[simp] theorem vertexEquiv_top (p m : ℕ) :
    vertexEquiv p m (Fin.natAdd (m + 1) (Fin.natAdd p (Fin.last p))) = GAMMA.topVertex p m := by
  simp only [vertexEquiv, Equiv.coe_fn_mk, Fin.append_right, Fin.snoc_last]

/-- Reindex vertex values into the common order; Z, `eq:corner-vertices`. -/
noncomputable def reindex (p m : ℕ) :
    (Fin ((m + 1) + (p + (p + 1))) → ℝ) →L[ℝ] (GAMMA.Vertices p m → ℝ) :=
  ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj ((vertexEquiv p m).symm r)

/-- The marks agree occurrence by occurrence under the permutation;
Z, `eq:corner-vertices`. -/
theorem vertices_transport {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0) (a : Fin (m + 1) → ℝ)
    (r : Fin ((m + 1) + (p + (p + 1)))) :
    vertices c s t a r = GAMMA.vertexPoints c s t a (vertexEquiv p m r) := by
  refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_) (fun i => ?_)) r
  · simp [vertices, GAMMA.vertexPoints, GAMMA.bottomVertex]
  · simp [vertices, GAMMA.vertexPoints, GAMMA.leftVertex]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [vertices, vertexEquiv_top, GAMMA.vertexPoints, GAMMA.topVertex,
        Fin.append_left, Fin.append_right, Fin.snoc_last]
    · simp [vertices, GAMMA.vertexPoints, GAMMA.rightVertex]

/-- Starting levels agree under the same permutation; Z, `eq:corner-vertices`. -/
theorem levels_transport (p m : ℕ) (r : Fin ((m + 1) + (p + (p + 1)))) :
    levels p m r = GAMMA.vertexLevels p m (vertexEquiv p m r) := by
  refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_) (fun i => ?_)) r
  · simp [levels, GAMMA.vertexLevels, GAMMA.bottomVertex]
  · simp [levels, GAMMA.vertexLevels, GAMMA.leftVertex]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [levels, vertexEquiv_top, GAMMA.vertexLevels, GAMMA.topVertex,
        Fin.append_left, Fin.append_right]
    · simp [levels, GAMMA.vertexLevels, GAMMA.rightVertex]

/-- Actual free-energy vectors use the identical model and scale after
reindexing; Z, `eq:corner-vertices`. -/
theorem freeEnergyVector_transport {β : PositiveReal} {φ : RealMollifier} {p m : ℕ}
    (M : Model β φ.toFun) (ε : ℝ≥0) (c : ℝ) (s t : Fin p → ℝ≥0) (a : Fin (m + 1) → ℝ) :
    reindex p m (freeEnergyVector M ε (vertices c s t a) (levels p m)) =
      freeEnergyVector M ε (GAMMA.vertexPoints c s t a) (GAMMA.vertexLevels p m) := by
  ext r
  change F M ε _ _ = F M ε _ _
  rw [vertices_transport, levels_transport, Equiv.apply_symm_apply]

/-- Horizontal differences of the vertices in Z `eq:corner-vertices`. -/
noncomputable def horizontalMap (p m : ℕ) :
    (Fin ((m + 1) + (p + (p + 1))) → ℝ) →L[ℝ]
      ((Fin p → ℝ) × (Fin m → ℝ)) :=
  (GAMMA.horizontalMap p m).comp (reindex p m)

/-- The vertical difference at the corner in Z `eq:corner-vertices`. -/
noncomputable def verticalMap (p m : ℕ) :
    (Fin ((m + 1) + (p + (p + 1))) → ℝ) →L[ℝ] ℝ :=
  (GAMMA.verticalMap p m).comp (reindex p m)

/-- Both linear maps are the common maps on the permuted vector;
Z, `eq:corner-vertices`. -/
theorem maps_transport {p m : ℕ} (z : Fin ((m + 1) + (p + (p + 1))) → ℝ) :
    horizontalMap p m z = GAMMA.horizontalMap p m (reindex p m z) ∧
    verticalMap p m z = GAMMA.verticalMap p m (reindex p m z) := ⟨rfl, rfl⟩

/-- The bounded-gradient vertex pullback of a compact corner test;
Z `eq:corner-vertices` and ZH-E2. -/
noncomputable def vertexTest {p m : ℕ} (test : CornerTest p m) (β : ℝ) :
    BoundedGradientTest ((m + 1) + (p + (p + 1))) :=
  ⟨fun z => test.val (horizontalMap p m z, Real.exp (β * verticalMap p m z)),
    by exact BurkeLayer.corner_pullback_regular test β (horizontalMap p m) (verticalMap p m)⟩

/-- The pulled-back test is the common test after reindexing;
Z, `eq:corner-vertices`. -/
theorem vertexTest_transport {p m : ℕ} (test : CornerTest p m) (b : ℝ)
    (z : Fin ((m + 1) + (p + (p + 1))) → ℝ) :
    (vertexTest test b).val z = (GAMMA.vertexTest b test).val (reindex p m z) := rfl

/-- Coordinate derivatives follow the vertex permutation;
Z, `eq:total-derivative-zero`. -/
theorem testPartial_transport {p m : ℕ} (test : CornerTest p m) (b : ℝ)
    (z : Fin ((m + 1) + (p + (p + 1))) → ℝ)
    (r : Fin ((m + 1) + (p + (p + 1)))) :
    testPartial (vertexTest test b) r z =
      testPartial (GAMMA.vertexTest b test) (vertexEquiv p m r) (reindex p m z) := by
  classical
  have hd := ((GAMMA.vertexTest b test).property.1.differentiable one_ne_zero _).hasFDerivAt.comp z
    (reindex p m).hasFDerivAt
  change fderiv ℝ ((GAMMA.vertexTest b test).val ∘ reindex p m) z (Pi.single r 1) = _
  rw [hd.fderiv]
  change fderiv ℝ (GAMMA.vertexTest b test).val _ (reindex p m (Pi.single r 1)) = _
  apply congrArg (fderiv ℝ (GAMMA.vertexTest b test).val (reindex p m z))
  ext i
  change (Pi.single r 1 : Fin ((m + 1) + (p + (p + 1))) → ℝ) ((vertexEquiv p m).symm i) =
    (Pi.single (vertexEquiv p m r) 1 : GAMMA.Vertices p m → ℝ) i
  simp only [Pi.single_apply, Equiv.symm_apply_eq]

/-- Every derivative contraction is unchanged by reindexing;
Z, `eq:corner-vertices`–`eq:corner-telescoping`. -/
theorem derivative_sum_transport {p m : ℕ} (test : CornerTest p m) (b : ℝ)
    (z w : Fin ((m + 1) + (p + (p + 1))) → ℝ) :
    (∑ r, testPartial (vertexTest test b) r z * w r) =
      ∑ r, testPartial (GAMMA.vertexTest b test) r (reindex p m z) * reindex p m w r := by
  simp_rw [testPartial_transport]
  exact Fintype.sum_equiv (vertexEquiv p m) _ _ (fun r => by
    simp only [reindex, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      Equiv.symm_apply_apply])

/-- Evaluating the vertex coordinates recovers the corner variables;
Z `eq:corner-vertices`. -/
theorem vertexCoordinates_eval {β : PositiveReal} {φ : RealMollifier} {p m : ℕ}
    (M : Model β φ.toFun) (c : ℝ) (s t : Fin p → ℝ≥0) (a : Fin (m + 1) → ℝ)
    (ha0 : a 0 = c) :
    (horizontalMap p m (freeEnergyVector M 0 (vertices c s t a) (levels p m)),
      Real.exp (β.val * verticalMap p m
        (freeEnergyVector M 0 (vertices c s t a) (levels p m)))) =
      cornerVariables M c s t a := by
  simpa only [horizontalMap, verticalMap, ContinuousLinearMap.comp_apply,
    freeEnergyVector_transport] using GAMMA.vertex_corner_eq M c s t a ha0

/-- Evaluating the vertex pullback recovers the corner test;
Z `eq:corner-vertices`. -/
theorem vertexTest_eval {β : PositiveReal} {φ : RealMollifier} {p m : ℕ}
    (M : Model β φ.toFun) (c : ℝ) (s t : Fin p → ℝ≥0) (a : Fin (m + 1) → ℝ)
    (ha0 : a 0 = c) (test : CornerTest p m) :
    (vertexTest test β.val).val (freeEnergyVector M 0 (vertices c s t a) (levels p m)) =
      test.val (cornerVariables M c s t a) :=
  congrArg test.val (vertexCoordinates_eval M c s t a ha0)

/-- The initial vertices before the horizontal interval in Z
`eq:horizontal-telescoping`, including every upper vertex. -/
def prefixVertices (p m : ℕ) (j : Fin m) : Finset (Fin ((m + 1) + (p + (p + 1)))) :=
  Finset.univ.filter (fun r => r.val ≤ j.val ∨ m + 1 ≤ r.val)

/-- The prefix shift is its coordinate indicator; Z
`eq:horizontal-telescoping`. -/
theorem prefix_direction {p m : ℕ} (j : Fin m) :
    (∑ r ∈ prefixVertices p m j, Pi.single r (1 : ℝ)) =
      Fin.append (fun i : Fin (m + 1) => if i.val ≤ j.val then 1 else 0)
        (fun _ : Fin (p + (p + 1)) => 1) := by
  classical
  funext r
  simp only [Finset.sum_apply, Pi.single_apply, prefixVertices, Finset.sum_ite_eq,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · simp only [Fin.val_castAdd, Fin.append_left,
      show ¬m + 1 ≤ i.val from Nat.not_le.mpr i.isLt, or_false]
  · simp only [Fin.val_natAdd, Fin.append_right,
      show m + 1 ≤ m + 1 + i.val from Nat.le_add_right _ _, or_true, ↓reduceIte]

/-- The Gaussian prefix is the common ordered prefix after permutation;
Z, `eq:horizontal-telescoping`. -/
theorem prefixVertices_transport {p m : ℕ} (j : Fin m)
    (r : Fin ((m + 1) + (p + (p + 1)))) :
    r ∈ prefixVertices p m j ↔ vertexEquiv p m r ≤ GAMMA.bottomVertex j.castSucc := by
  refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_) (fun i => ?_)) r
  · simp [prefixVertices, GAMMA.bottomVertex, Fin.le_iff_val_le_val, -Fin.val_fin_le]
    omega
  · simp [prefixVertices, GAMMA.leftVertex, GAMMA.bottomVertex,
      Fin.le_iff_val_le_val, -Fin.val_fin_le]
    omega
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [prefixVertices, vertexEquiv_top, GAMMA.topVertex, GAMMA.bottomVertex,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd, Fin.val_last, Fin.val_castAdd,
        Fin.val_zero, Fin.val_castSucc, Fin.le_iff_val_le_val]
      omega
    · simp [prefixVertices, GAMMA.rightVertex, GAMMA.bottomVertex,
        Fin.le_iff_val_le_val, -Fin.val_fin_le]
      omega

/-- Horizontal prefix directions use the same occurrences after reindexing;
Z, `eq:horizontal-telescoping`. -/
theorem prefixShift_transport {p m : ℕ} (j : Fin m) :
    reindex p m (∑ r ∈ prefixVertices p m j, Pi.single r (1 : ℝ)) =
      GAMMA.horizontalPrefixShift (p := p) j := by
  ext r
  simp only [reindex, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    GAMMA.horizontalPrefixShift, Finset.mem_Iic,
    Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
  simp only [prefixVertices_transport, Equiv.apply_symm_apply]

/-- The horizontal and vertical maps of the prefix shift are the single
lower increment insertion and zero; Z `eq:horizontal-telescoping`. -/
theorem prefix_maps {p m : ℕ} (j : Fin m) :
    horizontalMap p m (∑ r ∈ prefixVertices p m j, Pi.single r (1 : ℝ)) =
      (0, -Pi.single j 1) ∧
    verticalMap p m (∑ r ∈ prefixVertices p m j, Pi.single r (1 : ℝ)) = 0 := by
  simpa only [horizontalMap, verticalMap, ContinuousLinearMap.comp_apply, prefixShift_transport]
    using GAMMA.horizontal_prefix_maps (p := p) j

/-- Common vertex shifts leave all corner variables fixed; Z
`eq:total-derivative-zero`. -/
theorem common_maps (p m : ℕ) :
    horizontalMap p m (∑ r, Pi.single r (1 : ℝ)) = 0 ∧
    verticalMap p m (∑ r, Pi.single r (1 : ℝ)) = 0 := by
  have he : reindex p m (∑ r, Pi.single r (1 : ℝ)) = GAMMA.commonShift p m := by
    ext r
    simp [reindex, GAMMA.commonShift, Pi.single_apply]
  simpa only [horizontalMap, verticalMap, ContinuousLinearMap.comp_apply, he]
    using GAMMA.common_maps p m

/-- Vertex derivatives have zero total and the prescribed horizontal
prefix contraction; Z `eq:total-derivative-zero` and
`eq:horizontal-telescoping`. -/
theorem vertex_derivative_sums {p m : ℕ} (test : CornerTest p m) (β : ℝ)
    (z : Fin ((m + 1) + (p + (p + 1))) → ℝ) (j : Fin m) :
    (∑ r, testPartial (vertexTest test β) r z) = 0 ∧
    -(∑ r ∈ prefixVertices p m j, testPartial (vertexTest test β) r z) =
      cornerHorizontalPartial test j (horizontalMap p m z, Real.exp (β * verticalMap p m z)) := by
  classical
  have hs := GAMMA.vertex_derivative_sums test β (reindex p m z) j
  have hc := derivative_sum_transport test β z (fun _ => 1)
  have hp := derivative_sum_transport test β z (∑ r ∈ prefixVertices p m j, Pi.single r 1)
  simp only [reindex, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, mul_one] at hc
  rw [prefixShift_transport] at hp
  simp only [GAMMA.horizontalPrefixShift,
    Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hp
  exact ⟨hc.trans hs.1, by rw [hp]; exact hs.2⟩

/-- Between consecutive mesh points the lower marked vertices are precisely
the initial segment; Z `eq:horizontal-telescoping`. -/
theorem mesh_prefix {m : ℕ} (a : Fin (m + 1) → ℝ) (ha : StrictMono a)
    (j : Fin m) (x : ℝ) (hx : x ∈ Ioo (a j.castSucc) (a j.succ)) (i : Fin (m + 1)) :
    a i < x ↔ i.val ≤ j.val := by
  constructor
  · intro hi
    by_contra hn
    have hle : j.succ ≤ i := by exact Nat.not_le.mp hn
    exact (not_lt_of_ge (ha.monotone hle)) (hi.trans hx.2)
  · intro hi
    exact (ha.monotone (show i ≤ j.castSucc from hi)).trans_lt hx.1

/-- There is no lower marked vertex inside a mesh interval;
Z `eq:global-Gaussian-Stein`. -/
theorem mesh_ne {m : ℕ} (a : Fin (m + 1) → ℝ) (ha : StrictMono a)
    (j : Fin m) (x : ℝ) (hx : x ∈ Ioo (a j.castSucc) (a j.succ)) (i : Fin (m + 1)) :
    x ≠ a i := by
  intro he
  have hi : i.val ≤ j.val := by
    by_contra hn
    have hle : j.succ ≤ i := by exact Nat.not_le.mp hn
    exact (not_lt_of_ge (ha.monotone hle)) (he ▸ hx.2)
  have hl := ha.monotone (show i ≤ j.castSucc from hi)
  exact (not_lt_of_ge hl) (he ▸ hx.1)

/-- All upper vertices lie to the left of the corner;
Z `eq:upper-path-variables`. -/
theorem upper_vertex_le {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0)
    (a : Fin (m + 1) → ℝ) (i : Fin (p + (p + 1))) :
    vertices c s t a (Fin.natAdd (m + 1) i) ≤ c := by
  simp only [vertices, Fin.append_right]
  refine Fin.addCases (fun r => ?_) (fun r => ?_) i
  · simp only [Fin.append_left]
    exact sub_le_self _ (s _).property
  · simp only [Fin.append_right]
    refine Fin.lastCases ?_ (fun r => ?_) r
    · simp only [Fin.snoc_last, le_refl]
    · simp only [Fin.snoc_castSucc]
      exact sub_le_self _ (t _).property

/-- The entrance coefficients between mesh points are zero or one on the
vertex prefix; Z `eq:multilevel-identity` and
`eq:horizontal-telescoping`. -/
theorem kernel_eq_prefix {β : PositiveReal} {φ : RealMollifier} {p m : ℕ}
    (M : Model β φ.toFun) (c : ℝ) (s t : Fin p → ℝ≥0) (a : Fin (m + 1) → ℝ)
    (ha : StrictMono a) (ha0 : a 0 = c) (j : Fin m) (x : ℝ)
    (hx : x ∈ Ioo (a j.castSucc) (a j.succ))
    (r : Fin ((m + 1) + (p + (p + 1)))) :
    limitKernel M (levels p m r) x (vertices c s t a r) =
      terminalProbability M 0 x - if r ∈ prefixVertices p m j then 1 else 0 := by
  classical
  have hQ : IsProbabilityMeasure (Q M 0 x 0) :=
    (truncatedQ_probability_provider M 0 x 0 fullCutoff (zeroTilt β)).2
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · have hne := mesh_ne a ha j x hx i
    have hlt := mesh_prefix a ha j x hx i
    have he : (a i - x < 0) ↔ i.val ≤ j.val := by
      rw [sub_lt_zero, hlt]
    simp only [limitKernel, levels, vertices, Fin.append_left, entranceProbability,
      ↓reduceIte, he, prefixVertices, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_castAdd, show ¬m + 1 ≤ i.val from Nat.not_le.mpr i.isLt, or_false,
      hne.symm, false_and, sub_zero]
    split_ifs with hi <;> simp only [hi, Set.ofPred_true, measure_univ,
      ENNReal.toReal_one, Set.ofPred_false, measure_empty, ENNReal.toReal_zero]
  · have hcx : c < x := by
      rw [← ha0]
      exact (ha.monotone (Fin.zero_le j.castSucc)).trans_lt hx.1
    have hy : vertices c s t a (Fin.natAdd (m + 1) i) < x :=
      (upper_vertex_le c s t a i).trans_lt hcx
    have hmass : (Q M 0 x 0)
        {γ | vertices c s t a (Fin.natAdd (m + 1) i) - x < γ} = 1 := by
      apply le_antisymm
      · exact (measure_mono (subset_univ _)).trans_eq (measure_univ)
      · rw [← (endpoint_atomless_provider M 0 x).1]
        apply measure_mono
        intro γ hγ
        exact (sub_neg.mpr hy).trans hγ
    simp only [limitKernel, levels, Fin.append_right, entranceProbability,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, and_false, sub_zero,
      hmass, ENNReal.toReal_one, prefixVertices, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.val_natAdd,
      show m + 1 ≤ m + 1 + i.val from Nat.le_add_right _ _, or_true]

/-- The common terminal coefficient cancels and the prefix contracts to the
horizontal derivative; Z `eq:global-Gaussian-Stein`. -/
theorem corner_kernel_contraction {β : PositiveReal} {φ : RealMollifier} {p m : ℕ}
    (M : Model β φ.toFun) (c : ℝ) (s t : Fin p → ℝ≥0) (a : Fin (m + 1) → ℝ)
    (ha : StrictMono a) (ha0 : a 0 = c) (test : CornerTest p m) (j : Fin m) (x : ℝ)
    (hx : x ∈ Ioo (a j.castSucc) (a j.succ)) :
    (∑ r, testPartial (vertexTest test β.val) r
      (freeEnergyVector M 0 (vertices c s t a) (levels p m)) *
        limitKernel M (levels p m r) x (vertices c s t a r)) =
      cornerHorizontalPartial test j (cornerVariables M c s t a) := by
  have hs := vertex_derivative_sums test β.val
    (freeEnergyVector M 0 (vertices c s t a) (levels p m)) j
  rw [vertexCoordinates_eval M c s t a ha0] at hs
  simp_rw [kernel_eq_prefix M c s t a ha ha0 j x hx]
  exact vertex_gaussian_contraction _ (prefixVertices p m j) _ _ hs.1 hs.2

/-- Endpoint continuity permits integration over a closed mesh interval;
Z `eq:global-Gaussian-Stein`. -/
theorem corner_expected_continuous {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0) (a : Fin (m + 1) → ℝ)
    (ha0 : a 0 = c) (test : CornerTest p m) :
    (∀ x : ℝ, Integrable (fun M => test.val (cornerVariables M c s t a) * F M 0 x 0) P) ∧
    Continuous (fun x => ∫ M, test.val (cornerVariables M c s t a) * F M 0 x 0 ∂P) := by
  have hc := BurkeLayer.expected_product_continuous P hB hind
    (by omega : 1 ≤ (m + 1) + (p + (p + 1))) (vertices c s t a) (levels p m)
    (vertexTest test β.val)
  simpa only [vertexTest_eval _ c s t a ha0 test] using hc

/-- The horizontal derivative is bounded and integrable before the Stein
identity is applied; Z `eq:global-Gaussian-Stein`. -/
theorem integrable_corner_partial {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0) (a : Fin (m + 1) → ℝ)
    (test : CornerTest p m) (j : Fin m) :
    Integrable (fun M => cornerHorizontalPartial test j (cornerVariables M c s t a)) P := by
  have hc : Continuous (cornerHorizontalPartial test j) :=
    (test.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (test.property.2.1.fderiv_apply ℝ ((0, Pi.single j 1), 0)).exists_bound_of_continuous hc
  apply (integrable_const (μ := P) C).mono' ((hc.measurable.comp (measurable_cornerVariables c s t a)).aestronglyMeasurable)
  exact Eventually.of_forall fun M => hC _

/-- Split one lower coordinate from its complement in Z
`rem:Stein-operators`. -/
noncomputable def splitCorner (p m : ℕ) (j : Fin m) :
    (((Fin p → ℝ) × (Fin m → ℝ)) × ℝ) ≃L[ℝ]
      ((((Fin p → ℝ) × ℝ) × ({i : Fin m // i ≠ j} → ℝ)) × ℝ) := by
  classical
  exact LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (((z.1.1, z.2), fun i => z.1.2 i.val), z.1.2 j)
      invFun := fun w => ((w.1.1.1, fun i => if hi : i = j then w.2 else w.1.2 ⟨i, hi⟩), w.1.1.2)
      left_inv := by
        intro z
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · funext i
            change (if hi : i = j then z.1.2 j else z.1.2 i) = z.1.2 i
            split_ifs with hi
            · exact congrArg z.1.2 hi.symm
            · rfl
        · rfl
      right_inv := by
        intro w
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · funext i
            exact dite_eq_right i.property
        · exact dite_eq_left rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Evaluation of the split coordinates in Z `rem:Stein-operators`. -/
theorem splitCorner_apply {p m : ℕ} (j : Fin m)
    (z : ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ) :
    splitCorner p m j z = (((z.1.1, z.2), fun i => z.1.2 i.val), z.1.2 j) := rfl

/-- Compact tests of the complement times a compact scalar test give
admissible corner tests; Z `rem:Stein-operators`. -/
noncomputable def tensorTest {p m : ℕ} (j : Fin m)
    (h : (((Fin p → ℝ) × ℝ) × ({i : Fin m // i ≠ j} → ℝ)) → ℝ)
    (hh : is_compact_c1_test {z | 0 < z.1.2} h)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) : CornerTest p m := by
  let e := splitCorner p m j
  let T := fun w : (((Fin p → ℝ) × ℝ) × ({i : Fin m // i ≠ j} → ℝ)) × ℝ => h w.1 * f w.2
  have hT : HasCompactSupport T := by
    apply HasCompactSupport.intro (hh.2.1.prod hfc)
    intro w hw
    by_cases hu : w.1 ∈ tsupport h
    · have hv : w.2 ∉ tsupport f := fun hv => hw ⟨hu, hv⟩
      exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hv)
    · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hu) _
  refine ⟨T ∘ e, (hh.1.comp (contDiff_fst.comp e.contDiff)).mul
    (hf.comp (contDiff_snd.comp e.contDiff)), hT.comp_homeomorph e.toHomeomorph, ?_⟩
  have hs : tsupport (T ∘ e) ⊆ (fun z => (e z).1) ⁻¹' tsupport h := by
    apply closure_minimal
    · intro z hz
      exact subset_tsupport h (left_ne_zero_of_mul (show h (e z).1 * f (e z).2 ≠ 0 from hz))
    · exact isClosed_closure.preimage (continuous_fst.comp e.continuous)
  intro z hz
  exact hh.2.2 (hs hz)

/-- Evaluation of the compact product test in Z `rem:Stein-operators`. -/
theorem tensorTest_eval {p m : ℕ} (j : Fin m)
    (h : (((Fin p → ℝ) × ℝ) × ({i : Fin m // i ≠ j} → ℝ)) → ℝ)
    (hh : is_compact_c1_test {z | 0 < z.1.2} h)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (z : ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ) :
    (tensorTest j h hh f hf hfc).val z =
      h ((z.1.1, z.2), fun i => z.1.2 i.val) * f (z.1.2 j) := rfl

/-- Differentiating the product test changes only its scalar factor;
Z `rem:Stein-operators`. -/
theorem tensorTest_partial {p m : ℕ} (j : Fin m)
    (h : (((Fin p → ℝ) × ℝ) × ({i : Fin m // i ≠ j} → ℝ)) → ℝ)
    (hh : is_compact_c1_test {z | 0 < z.1.2} h)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (z : ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ) :
    cornerHorizontalPartial (tensorTest j h hh f hf hfc) j z =
      h ((z.1.1, z.2), fun i => z.1.2 i.val) * deriv f (z.1.2 j) := by
  classical
  let T := tensorTest j h hh f hf hfc
  let e : ((Fin p → ℝ) × (Fin m → ℝ)) × ℝ := ((0, Pi.single j 1), 0)
  have hline : HasDerivAt (fun u : ℝ => z + u • e) e 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have hd := (T.property.1.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp only [zero_smul, add_zero])
  have he (u : ℝ) : T.val (z + u • e) =
      h ((z.1.1, z.2), fun i => z.1.2 i.val) * f (z.1.2 j + u) := by
    rw [tensorTest_eval]
    congr 2
    · apply Prod.ext
      · change (z.1.1 + u • 0, z.2 + u • 0) = (z.1.1, z.2)
        simp only [smul_zero, add_zero]
      · funext i
        change (z.1.2 + u • Pi.single j (1 : ℝ) : Fin m → ℝ) i.val = z.1.2 i.val
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne i.property, smul_zero, add_zero]
    · change (z.1.2 + u • Pi.single j (1 : ℝ) : Fin m → ℝ) j = z.1.2 j + u
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  have heq := funext he
  simp only [Function.comp_def] at hd
  rw [heq] at hd
  have hd' := ((hf.differentiable one_ne_zero (z.1.2 j)).hasDerivAt.comp_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).const_add (z.1.2 j)) (by simp only [id_eq, add_zero])).const_mul
      (h ((z.1.1, z.2), fun i => z.1.2 i.val))
  change fderiv ℝ T.val z e = _
  simpa only [mul_one] using hd.unique hd'

end KPZHorizon.Zhang.GAUSS
