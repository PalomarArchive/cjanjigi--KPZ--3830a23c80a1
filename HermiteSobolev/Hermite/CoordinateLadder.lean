module

public import HermiteSobolev.Hermite.PlaneBasis
public import HermiteSobolev.Hermite.Oscillator
public import HermiteSobolev.Hermite.Coefficients
public import HermiteSobolev.Space.SchwartzCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Ladder estimates for the lower Sobolev bound

The coordinate ladder operators shift Hermite coefficients by one index.
Injective reindexing controls their weighted square sums, as used in
`eq:SobWe` in `sec:WNsetting`.
-/

@[expose] public noncomputable section

namespace HermiteSobolev.SobolevLower

open MeasureTheory
open scoped SchwartzMap

/-- The coordinate selected by `isSpace`, with `false` denoting time (`eq:SobWe`). -/
def coordinate (isSpace : Bool) : Plane →L[ℝ] ℝ :=
  if isSpace then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ

/-- The selected Hermite index (`eq:SobWe`). -/
def index (isSpace : Bool) (i : ℕ × ℕ) : ℕ := if isSpace then i.2 else i.1

/-- The adjacent higher Hermite index in the selected coordinate (`eq:SobWe`). -/
def successor (isSpace : Bool) (i : ℕ × ℕ) : ℕ × ℕ :=
  if isSpace then (i.1, i.2 + 1) else (i.1 + 1, i.2)

/-- The selected coordinate derivative on Schwartz functions (`eq:SobWe`). -/
def coordinateDeriv (isSpace : Bool) (f : Schwartz) : Schwartz :=
  if isSpace then spaceDeriv f else timeDeriv f

/-- Multiplication by a coordinate preserves the Schwartz class (`eq:SobWe`). -/
def coordinateMul (isSpace : Bool) (f : Schwartz) : Schwartz :=
  SchwartzMap.smulLeftCLM ℝ (coordinate isSpace) f

/-- The annihilation operator in a selected coordinate (`eq:SobWe`). -/
def annihilation (isSpace : Bool) (f : Schwartz) : Schwartz :=
  coordinateMul isSpace f + coordinateDeriv isSpace f

/-- The creation operator in a selected coordinate (`eq:SobWe`). -/
def creation (isSpace : Bool) (f : Schwartz) : Schwartz :=
  coordinateMul isSpace f - coordinateDeriv isSpace f

local notation "energy" => (fun (b : HilbertBasis (ℕ × ℕ) ℝ L2)
  (k : ℕ) (f : Schwartz) => ∑' i, oscillatorEigenvalue i ^ k * (HilbertBasis.repr b (SchwartzMap.toLp f 2 volume)) i ^ 2)

private theorem coordinateMul_apply (isSpace : Bool) (f : Schwartz) (z : Plane) :
    coordinateMul isSpace f z = coordinate isSpace z * f z := by
  rw [coordinateMul, SchwartzMap.smulLeftCLM_apply_apply
    (coordinate isSpace).hasTemperateGrowth, smul_eq_mul]

private theorem coordinate_apply (isSpace : Bool) (z : Plane) :
    coordinate isSpace z = if isSpace then z.2 else z.1 := by
  cases isSpace <;> rfl

/-- Hermite coefficients are integrable pairings with their pointwise representatives
(`sec:WNsetting`). -/
theorem coefficient_eq_integral (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (f : Schwartz) (i : ℕ × ℕ) :
    Integrable (fun z => f z * planeHermite i z) volume ∧
    b.repr (f.toLp 2 volume) i = ∫ z, f z * planeHermite i z :=
  schwartz_hermite_repr_eq_integral b hb f i

private theorem integral_adjoint (isSpace : Bool) (f g : Schwartz) :
    Integrable (fun z => annihilation isSpace f z * g z) volume ∧
    Integrable (fun z => f z * creation isSpace g z) volume ∧
    (∫ z, annihilation isSpace f z * g z) = ∫ z, f z * creation isSpace g z := by
  refine ⟨schwartz_integrable_product _ _, schwartz_integrable_product _ _, ?_⟩
  -- Integration by parts interchanges creation and annihilation.
  have hder : (∫ z, coordinateDeriv isSpace f z * g z) =
      -(∫ z, f z * coordinateDeriv isSpace g z) := by
    cases isSpace
    · exact (integral_timeDeriv_mul f g).2.2
    · exact (integral_spaceDeriv_mul f g).2.2
  have hmul : (∫ z, coordinateMul isSpace f z * g z) =
      ∫ z, f z * coordinateMul isSpace g z := by
    simp_rw [coordinateMul_apply]
    congr 1
    funext z
    ring
  simp only [annihilation, creation, add_apply, sub_apply, add_mul, mul_sub]
  rw [integral_add (schwartz_integrable_product _ _) (schwartz_integrable_product _ _),
    integral_sub (schwartz_integrable_product _ _) (schwartz_integrable_product _ _), hmul, hder,
    sub_eq_add_neg]

private theorem tensor_ladders (isSpace : Bool) (i : ℕ × ℕ) (e : Schwartz)
    (he : ∀ z, e z = planeHermite i z) :
    (∀ z, creation isSpace e z =
      Real.sqrt (2 * ((index isSpace i : ℝ) + 1)) * planeHermite (successor isSpace i) z) ∧
    (∀ z, annihilation isSpace e z =
      if index isSpace i = 0 then 0 else
        Real.sqrt (2 * (index isSpace i : ℝ)) *
          planeHermite (if isSpace then (i.1, i.2 - 1) else (i.1 - 1, i.2)) z) := by
  -- Differentiate the two tensor factors in their selected coordinates.
  have hm := (contDiff_hermite i.1).differentiable
    (by simp)
  have hn := (contDiff_hermite i.2).differentiable
    (by simp)
  have hd := fderiv_tensor e (hermite i.1) (hermite i.2) he hm hn
  have ht (z : Plane) : timeDeriv e z = deriv (hermite i.1) z.1 * hermite i.2 z.2 := by
    change fderiv ℝ e z (1, 0) = _
    simpa only [one_mul, zero_mul, zero_add, add_zero] using hd (1, 0) z
  have hx (z : Plane) : spaceDeriv e z = hermite i.1 z.1 * deriv (hermite i.2) z.2 := by
    change fderiv ℝ e z (0, 1) = _
    simpa only [one_mul, zero_mul, zero_add, add_zero] using hd (0, 1) z
  -- Apply the one-dimensional ladder identities, including the ground state.
  obtain ⟨hzero, hraise, hlower, _⟩ := Hermite.ladder
  constructor
  · intro z
    cases isSpace <;>
      simp only [creation, sub_apply, coordinateDeriv, Bool.false_eq_true,
        ↓reduceIte, coordinateMul_apply, coordinate_apply,
        he, planeHermite, index, successor, ht, hx]
    · linear_combination hermite i.2 z.2 * hraise i.1 z.1
    · linear_combination hermite i.1 z.1 * hraise i.2 z.2
  · intro z
    cases isSpace <;>
      simp only [annihilation, add_apply, coordinateDeriv, Bool.false_eq_true,
        ↓reduceIte, coordinateMul_apply, coordinate_apply,
        he, planeHermite, index, ht, hx]
    · rcases i with ⟨m, n⟩
      cases m with
      | zero => simp only [↓reduceIte]; linear_combination hermite n z.2 * hzero z.1
      | succ m =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        linear_combination hermite n z.2 * hlower m z.1
    · rcases i with ⟨m, n⟩
      cases n with
      | zero => simp only [↓reduceIte]; linear_combination hermite m z.1 * hzero z.2
      | succ n =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        linear_combination hermite m z.1 * hlower n z.2

/-- Annihilation reads the adjacent higher input coefficient (`eq:SobWe`). -/
theorem coefficient_annihilation (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (isSpace : Bool) (f : Schwartz) (i : ℕ × ℕ) :
    b.repr ((annihilation isSpace f).toLp 2 volume) i =
      Real.sqrt (2 * ((index isSpace i : ℝ) + 1)) * b.repr (f.toLp 2 volume) (successor isSpace i) := by
  -- Pair against a Schwartz Hermite representative and transfer the ladder.
  obtain ⟨e, he, _⟩ := Hermite.exists_unique_plane_schwartz i
  rw [(coefficient_eq_integral b hb _ _).2]
  simp_rw [← he]
  rw [(integral_adjoint isSpace f e).2.2]
  simp_rw [(tensor_ladders isSpace i e he).1]
  rw [(coefficient_eq_integral b hb _ _).2, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by ring

/-- Creation reads the adjacent lower input coefficient and vanishes at the
zero output index (`eq:SobWe`). -/
theorem coefficient_creation (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (isSpace : Bool) (f : Schwartz) (i : ℕ × ℕ) :
    b.repr ((creation isSpace f).toLp 2 volume) i = if index isSpace i = 0 then 0 else
      Real.sqrt (2 * (index isSpace i : ℝ)) *
        b.repr (f.toLp 2 volume) (if isSpace then (i.1, i.2 - 1) else (i.1 - 1, i.2)) := by
  -- The reverse adjoint pairing also records the zero output coefficient.
  obtain ⟨e, he, _⟩ := Hermite.exists_unique_plane_schwartz i
  have hadj : (∫ z, creation isSpace f z * e z) = ∫ z, f z * annihilation isSpace e z := by
    have h := (integral_adjoint isSpace e f).2.2
    simpa only [mul_comm] using h.symm
  rw [(coefficient_eq_integral b hb _ _).2]
  simp_rw [← he]
  rw [hadj]
  simp_rw [(tensor_ladders isSpace i e he).2]
  by_cases hi : index isSpace i = 0
  · simp only [hi, ↓reduceIte, mul_zero, integral_zero]
  · simp only [hi, ↓reduceIte]
    rw [(coefficient_eq_integral b hb _ _).2, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by ring

private theorem weight_ge_two (i : ℕ × ℕ) : 2 ≤ oscillatorEigenvalue i := by
  dsimp [oscillatorEigenvalue]
  linarith only [show (0 : ℝ) ≤ i.1 from Nat.cast_nonneg _,
    show (0 : ℝ) ≤ i.2 from Nat.cast_nonneg _]

private theorem weight_nonneg (i : ℕ × ℕ) : 0 ≤ oscillatorEigenvalue i :=
  le_trans (by norm_num) (weight_ge_two i)

private theorem successor_injective (isSpace : Bool) : Function.Injective (successor isSpace) := by
  cases isSpace <;> intro i j h <;> simpa only [successor, Bool.false_eq_true, ↓reduceIte,
    Prod.mk.injEq, Nat.add_left_inj, Prod.ext_iff] using h

private theorem weight_successor (isSpace : Bool) (i : ℕ × ℕ) :
    oscillatorEigenvalue (successor isSpace i) = oscillatorEigenvalue i + 2 := by
  cases isSpace <;> simp only [oscillatorEigenvalue, successor, Bool.false_eq_true, ↓reduceIte,
    Nat.cast_add, Nat.cast_one] <;> ring

private theorem multiplier_le_weight (isSpace : Bool) (i : ℕ × ℕ) :
    2 * ((index isSpace i : ℝ) + 1) ≤ oscillatorEigenvalue i := by
  cases isSpace <;> dsimp [index, oscillatorEigenvalue] <;>
    linarith only [show (0 : ℝ) ≤ i.1 from Nat.cast_nonneg _,
      show (0 : ℝ) ≤ i.2 from Nat.cast_nonneg _]

private theorem shift_bound (k : ℕ) (a isDerivative c r : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ isDerivative)
    (hc : 0 ≤ c) (had : a ≤ 2 * isDerivative) (hcd : c ≤ isDerivative) :
    a ^ k * (Real.sqrt c * r) ^ 2 ≤ 2 ^ k * (isDerivative ^ (k + 1) * r ^ 2) := by
  rw [mul_pow, Real.sq_sqrt hc]
  calc
    a ^ k * (c * r ^ 2) ≤ (2 * isDerivative) ^ k * (isDerivative * r ^ 2) := by gcongr
    _ = _ := by rw [mul_pow, pow_succ]; ring

private theorem coefficient_creation_successor (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (isSpace : Bool) (f : Schwartz) (i : ℕ × ℕ) :
    b.repr ((creation isSpace f).toLp 2 volume) (successor isSpace i) =
      Real.sqrt (2 * ((index isSpace i : ℝ) + 1)) * b.repr (f.toLp 2 volume) i := by
  rw [coefficient_creation b hb]
  cases isSpace <;> simp [successor, index, Nat.cast_add, Nat.cast_one]

private theorem zero_index_of_not_range (isSpace : Bool) (i : ℕ × ℕ)
    (hi : i ∉ Set.range (successor isSpace)) : index isSpace i = 0 := by
  rcases i with ⟨m, n⟩
  cases isSpace
  · cases m with
    | zero => rfl
    | succ m => exact False.elim (hi ⟨(m, n), rfl⟩)
  · cases n with
    | zero => rfl
    | succ n => exact False.elim (hi ⟨(m, n), rfl⟩)

/-- Injective adjacent shifts bound both ladder energies by the next weighted
coefficient sum (`eq:SobWe`). -/
theorem ladder_energy_bounds (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (isSpace : Bool) (f : Schwartz) (k : ℕ)
    (hs : Summable (fun i => oscillatorEigenvalue i ^ (k + 1) * b.repr (f.toLp 2 volume) i ^ 2)) :
    (Summable (fun i => oscillatorEigenvalue i ^ k * b.repr ((annihilation isSpace f).toLp 2 volume) i ^ 2) ∧
      energy b k (annihilation isSpace f) ≤ 2 ^ k * energy b (k + 1) f) ∧
    (Summable (fun i => oscillatorEigenvalue i ^ k * b.repr ((creation isSpace f).toLp 2 volume) i ^ 2) ∧
      energy b k (creation isSpace f) ≤ 2 ^ k * energy b (k + 1) f) := by
  let F := fun i => oscillatorEigenvalue i ^ (k + 1) * b.repr (f.toLp 2 volume) i ^ 2
  let A := fun i => oscillatorEigenvalue i ^ k * b.repr ((annihilation isSpace f).toLp 2 volume) i ^ 2
  let B := fun i => oscillatorEigenvalue i ^ k * b.repr ((creation isSpace f).toLp 2 volume) i ^ 2
  have hF (i) : 0 ≤ F i := mul_nonneg (pow_nonneg (weight_nonneg i) _) (sq_nonneg _)
  have hA (i) : 0 ≤ A i := mul_nonneg (pow_nonneg (weight_nonneg i) _) (sq_nonneg _)
  have hB (i) : 0 ≤ B i := mul_nonneg (pow_nonneg (weight_nonneg i) _) (sq_nonneg _)
  -- The output weight and the squared ladder multiplier cost one input weight.
  have hshiftA (i) : A i ≤ 2 ^ k * F (successor isSpace i) := by
    dsimp [A, F]
    rw [coefficient_annihilation b hb]
    apply shift_bound k _ _ _ _ (weight_nonneg _) (weight_nonneg _) (by positivity)
    · rw [weight_successor]
      linarith only [weight_nonneg i]
    · exact (multiplier_le_weight isSpace i).trans (by rw [weight_successor]; linarith)
  have hshiftB (i) : B (successor isSpace i) ≤ 2 ^ k * F i := by
    dsimp [B, F]
    rw [coefficient_creation_successor b hb]
    apply shift_bound k _ _ _ _ (weight_nonneg _) (weight_nonneg _) (by positivity)
    · rw [weight_successor]
      linarith only [weight_ge_two i]
    · exact multiplier_le_weight isSpace i
  -- Annihilation restricts a summable family to an injective range.
  have hsA := ((hs.comp_injective (successor_injective isSpace)).mul_left (2 ^ k)).of_nonneg_of_le
    hA hshiftA
  have hboundA : energy b k (annihilation isSpace f) ≤ 2 ^ k * energy b (k + 1) f := by
    calc
      _ ≤ ∑' i, 2 ^ k * F (successor isSpace i) :=
        hsA.tsum_le_tsum hshiftA ((hs.comp_injective (successor_injective isSpace)).mul_left _)
      _ = 2 ^ k * ∑' i, F (successor isSpace i) := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (tsum_comp_le_tsum_of_inj hs hF (successor_injective isSpace)) (by positivity)
  -- Creation has zero coefficients off the same injective range.
  have hzero (i) (hi : i ∉ Set.range (successor isSpace)) : B i = 0 := by
    dsimp [B]
    rw [coefficient_creation b hb, ite_eq_left (zero_index_of_not_range isSpace i hi)]
    ring
  have hsBshift : Summable (B ∘ successor isSpace) :=
    (hs.mul_left (2 ^ k)).of_nonneg_of_le (fun i => hB _) hshiftB
  have hsB : Summable B := (successor_injective isSpace).summable_iff hzero |>.mp hsBshift
  have hboundB : energy b k (creation isSpace f) ≤ 2 ^ k * energy b (k + 1) f := by
    calc
      _ = ∑' i, B (successor isSpace i) :=
        ((successor_injective isSpace).tsum_eq (fun i hi => by
          by_contra hn
          exact hi (hzero i hn))).symm
      _ ≤ ∑' i, 2 ^ k * F i := hsBshift.tsum_le_tsum hshiftB (hs.mul_left _)
      _ = _ := tsum_mul_left
  exact ⟨⟨hsA, hboundA⟩, hsB, hboundB⟩

/-- A coordinate derivative or multiplier, viewed as a half-difference or half-sum
of ladders, satisfies the same weighted estimate (`eq:SobWe`). -/
theorem coordinate_energy_bound (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (isSpace isDerivative : Bool) (f : Schwartz) (k : ℕ)
    (hs : Summable (fun i => oscillatorEigenvalue i ^ (k + 1) * b.repr (f.toLp 2 volume) i ^ 2)) :
    let g := if isDerivative then coordinateDeriv isSpace f else coordinateMul isSpace f
    Summable (fun i => oscillatorEigenvalue i ^ k * b.repr (g.toLp 2 volume) i ^ 2) ∧
      energy b k g ≤ 2 ^ k * energy b (k + 1) f := by
  dsimp only
  obtain ⟨⟨hsA, hA⟩, hsB, hB⟩ := ladder_energy_bounds b hb isSpace f k hs
  let g := if isDerivative then coordinateDeriv isSpace f else coordinateMul isSpace f
  -- The scalar inequality for the half-sum and half-difference is uniform in the sign.
  have hpoint (i) : oscillatorEigenvalue i ^ k * b.repr (g.toLp 2 volume) i ^ 2 ≤
      (oscillatorEigenvalue i ^ k * b.repr ((annihilation isSpace f).toLp 2 volume) i ^ 2 +
        oscillatorEigenvalue i ^ k * b.repr ((creation isSpace f).toLp 2 volume) i ^ 2) / 2 := by
    have hadd : b.repr ((annihilation isSpace f).toLp 2 volume) i =
        b.repr ((coordinateMul isSpace f).toLp 2 volume) i + b.repr ((coordinateDeriv isSpace f).toLp 2 volume) i := by
      simp only [b.repr_apply_apply]
      change inner ℝ (b i) (SchwartzMap.toLpCLM ℝ ℝ 2 volume
        (coordinateMul isSpace f + coordinateDeriv isSpace f)) = _
      rw [map_add, inner_add_right]
      rfl
    have hsub : b.repr ((creation isSpace f).toLp 2 volume) i =
        b.repr ((coordinateMul isSpace f).toLp 2 volume) i - b.repr ((coordinateDeriv isSpace f).toLp 2 volume) i := by
      simp only [b.repr_apply_apply]
      change inner ℝ (b i) (SchwartzMap.toLpCLM ℝ ℝ 2 volume
        (coordinateMul isSpace f - coordinateDeriv isSpace f)) = _
      rw [map_sub, inner_sub_right]
      rfl
    rw [hadd, hsub]
    have hw := pow_nonneg (weight_nonneg i) k
    cases isDerivative <;> dsimp [g]
    · nlinarith only [mul_nonneg hw (sq_nonneg (b.repr ((coordinateDeriv isSpace f).toLp 2 volume) i))]
    · nlinarith only [mul_nonneg hw (sq_nonneg (b.repr ((coordinateMul isSpace f).toLp 2 volume) i))]
  have hsum := (hsA.add hsB).div_const 2
  have hsg := hsum.of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (weight_nonneg i) _) (sq_nonneg _)) hpoint
  refine ⟨hsg, ?_⟩
  calc
    _ ≤ ∑' i, (oscillatorEigenvalue i ^ k * b.repr ((annihilation isSpace f).toLp 2 volume) i ^ 2 +
        oscillatorEigenvalue i ^ k * b.repr ((creation isSpace f).toLp 2 volume) i ^ 2) / 2 :=
      hsg.tsum_le_tsum hpoint hsum
    _ = (energy b k (annihilation isSpace f) + energy b k (creation isSpace f)) / 2 := by
      rw [tsum_div_const, hsA.tsum_add hsB]
    _ ≤ _ := by linarith only [hA, hB]

private def coordinateWord (ops : List (Bool × Bool)) (f : Schwartz) : Schwartz :=
  ops.foldr (fun op g => if op.2 then coordinateDeriv op.1 g else coordinateMul op.1 g) f

private theorem energy_nonneg (b : HilbertBasis (ℕ × ℕ) ℝ L2) (k : ℕ) (f : Schwartz) :
    0 ≤ energy b k f := by
  apply tsum_nonneg
  intro i
  exact mul_nonneg (pow_nonneg (by dsimp [oscillatorEigenvalue]; positivity) _) (sq_nonneg _)

private theorem energy_mono (b : HilbertBasis (ℕ × ℕ) ℝ L2) (f : Schwartz)
    (k l : ℕ) (hkl : k ≤ l)
    (hs : Summable (fun i => oscillatorEigenvalue i ^ l * b.repr (f.toLp 2 volume) i ^ 2)) :
    Summable (fun i => oscillatorEigenvalue i ^ k * b.repr (f.toLp 2 volume) i ^ 2) ∧
      energy b k f ≤ energy b l f := by
  have hp (i) : oscillatorEigenvalue i ^ k * b.repr (f.toLp 2 volume) i ^ 2 ≤
      oscillatorEigenvalue i ^ l * b.repr (f.toLp 2 volume) i ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_right₀ _ hkl
    dsimp [oscillatorEigenvalue]
    linarith only [show (0 : ℝ) ≤ i.1 from Nat.cast_nonneg _,
      show (0 : ℝ) ≤ i.2 from Nat.cast_nonneg _]
  have hsk := hs.of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (by dsimp [oscillatorEigenvalue]; positivity) _) (sq_nonneg _)) hp
  exact ⟨hsk, hsk.tsum_le_tsum hp hs⟩

private theorem energy_zero (b : HilbertBasis (ℕ × ℕ) ℝ L2) (f : Schwartz) :
    energy b 0 f = ‖f.toLp 2 volume‖ ^ 2 := by
  simpa only [pow_zero, one_mul, HilbertBasis.repr_apply_apply, pow_two, real_inner_comm,
    real_inner_self_eq_norm_sq] using b.tsum_inner_mul_inner (f.toLp 2 volume) (f.toLp 2 volume)

private theorem word_energy_bound (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (ops : List (Bool × Bool)) (k : ℕ) (f : Schwartz) (horder : k + ops.length ≤ 4)
    (hs : Summable (fun i => oscillatorEigenvalue i ^ (k + ops.length) * b.repr (f.toLp 2 volume) i ^ 2)) :
    Summable (fun i => oscillatorEigenvalue i ^ k * b.repr ((coordinateWord ops f).toLp 2 volume) i ^ 2) ∧
      energy b k (coordinateWord ops f) ≤ 16 ^ ops.length * energy b (k + ops.length) f := by
  induction ops generalizing k with
  | nil =>
    simpa only [coordinateWord, List.foldr_nil, List.length_nil, Nat.add_zero, pow_zero,
      one_mul] using And.intro hs (le_refl (energy b k f))
  | cons op ops ih =>
    -- Apply the tail first with one more coefficient weight, then the leading operator.
    have horder' : k + 1 + ops.length ≤ 4 := by simp only [List.length_cons] at horder; omega
    have hs' : Summable (fun i => oscillatorEigenvalue i ^ (k + 1 + ops.length) * b.repr (f.toLp 2 volume) i ^ 2) := by
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hs
    obtain ⟨htail, htailBound⟩ := ih (k + 1) horder' hs'
    obtain ⟨hstep, hstepBound⟩ :=
      coordinate_energy_bound b hb op.1 op.2 (coordinateWord ops f) k htail
    have hk : (2 : ℝ) ^ k ≤ 16 := by
      calc
        _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = _ := by norm_num
    refine ⟨hstep, ?_⟩
    calc
      _ ≤ 2 ^ k * energy b (k + 1) (coordinateWord ops f) := hstepBound
      _ ≤ 16 * (16 ^ ops.length * energy b (k + 1 + ops.length) f) :=
        mul_le_mul hk htailBound (energy_nonneg _ _ _) (by norm_num)
      _ = _ := by
        simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1, pow_succ]
        ring

private theorem word_norm_bound (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (ops : List (Bool × Bool)) (f : Schwartz) (horder : ops.length ≤ 4)
    (hs : Summable (fun i => oscillatorEigenvalue i ^ 4 * b.repr (f.toLp 2 volume) i ^ 2)) :
    ‖(coordinateWord ops f).toLp 2 volume‖ ^ 2 ≤ 16 ^ 4 * energy b 4 f := by
  obtain ⟨hs', hm⟩ := energy_mono b f ops.length 4 horder hs
  obtain ⟨_, hw⟩ := word_energy_bound b hb ops 0 f (by simpa only [Nat.zero_add] using horder)
    (by simpa only [Nat.zero_add] using hs')
  rw [energy_zero] at hw
  calc
    _ ≤ 16 ^ ops.length * energy b ops.length f := by
      simpa only [Nat.zero_add] using hw
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num) horder) hm
      (energy_nonneg _ _ _) (by positivity)

private theorem coordinateWord_replicate (op : Bool × Bool) (n : ℕ) (f : Schwartz) :
    coordinateWord (List.replicate n op) f =
      ((fun g => if op.2 then coordinateDeriv op.1 g else coordinateMul op.1 g)^[n]) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, coordinateWord, List.foldr_cons,
      Function.iterate_succ_apply'] at *
    rw [ih]

/-- Each derivative through order four obeys the iterated ladder bound (`eq:SobWe`). -/
theorem partialDeriv_norm_bound (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (f : Schwartz) (α : ℕ × ℕ) (hα : α ∈ sobolevMultiIndices)
    (hs : Summable (fun i => oscillatorEigenvalue i ^ 4 * b.repr (f.toLp 2 volume) i ^ 2)) :
    ‖(partialDeriv α f).toLp 2 volume‖ ^ 2 ≤ 16 ^ 4 * energy b 4 f := by
  let ops := List.replicate α.1 (false, true) ++ List.replicate α.2 (true, true)
  have horder : ops.length ≤ 4 := by
    have h := (Finset.mem_filter.mp hα).2
    simpa only [ops, List.length_append, List.length_replicate, multiIndexOrder] using h
  have heq : coordinateWord ops f = partialDeriv α f := by
    simp only [ops, coordinateWord, List.foldr_append]
    change coordinateWord (List.replicate α.1 (false, true))
      (coordinateWord (List.replicate α.2 (true, true)) f) = _
    rw [coordinateWord_replicate, coordinateWord_replicate]
    rfl
  simpa only [heq] using word_norm_bound b hb ops f horder hs

private theorem coordinateMul_iterate_apply (isSpace : Bool) (n : ℕ) (f : Schwartz) (z : Plane) :
    ((coordinateMul isSpace)^[n]) f z = coordinate isSpace z ^ n * f z := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', coordinateMul,
      SchwartzMap.smulLeftCLM_apply_apply (coordinate isSpace).hasTemperateGrowth,
      smul_eq_mul, ih, pow_succ]
    ring

/-- Fourth coordinate multipliers control the integrable eighth-degree weight (`eq:SobWe`). -/
theorem weighted_integral_bound (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (f : Schwartz) (hs : Summable (fun i => oscillatorEigenvalue i ^ 4 * b.repr (f.toLp 2 volume) i ^ 2)) :
    Integrable (fun z : Plane => (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) volume ∧
      (∫ z : Plane, (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) ≤ 2 * 16 ^ 4 * energy b 4 f := by
  -- The two fourth coordinate powers are words of length four.
  have hq (isSpace : Bool) := word_norm_bound b hb (List.replicate 4 (isSpace, false)) f
    (by simp only [List.length_replicate, le_refl]) hs
  have heq (isSpace : Bool) : coordinateWord (List.replicate 4 (isSpace, false)) f =
      ((coordinateMul isSpace)^[4]) f := by
    rw [coordinateWord_replicate]
    rfl
  simp only [heq] at hq
  obtain ⟨ht, htn⟩ := schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) (((coordinateMul false)^[4]) f)
  obtain ⟨hx, hxn⟩ := schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) (((coordinateMul true)^[4]) f)
  have hvalues (z : Plane) :
      ((((coordinateMul false)^[4]) f) z) ^ 2 +
        ((((coordinateMul true)^[4]) f) z) ^ 2 =
      (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2 := by
    simp only [coordinateMul_iterate_apply, coordinate]
    change (z.1 ^ 4 * f z) ^ 2 + (z.2 ^ 4 * f z) ^ 2 = _
    ring
  have hint : Integrable (fun z : Plane => (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) volume := by
    exact (ht.add hx).congr (Filter.Eventually.of_forall hvalues)
  refine ⟨hint, ?_⟩
  have hsplit : (∫ z : Plane, (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) =
      ‖(((coordinateMul false)^[4]) f).toLp 2 volume‖ ^ 2 +
        ‖(((coordinateMul true)^[4]) f).toLp 2 volume‖ ^ 2 := by
    simp_rw [← hvalues]
    rw [integral_add ht hx, htn, hxn]
  rw [hsplit]
  linarith only [hq false, hq true]

end HermiteSobolev.SobolevLower
