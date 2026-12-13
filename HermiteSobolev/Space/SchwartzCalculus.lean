module

public import HermiteSobolev.Hermite.SchwartzL2
public import HermiteSobolev.Frozen.Space.HasWeightedSobolevNormSq
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Common plane Schwartz calculus

Directional commutation and polynomial product rules underlie the estimates
in `eq:SobWe`. The finite derivative sum and weighted expression are named here
independently of the affine actions that later use them.
-/

@[expose] public noncomputable section

open MeasureTheory LineDeriv

namespace HermiteSobolev

/-- Product Lebesgue measure is Haar on the plane of `sec:WNsetting`. -/
instance instIsAddHaarMeasureVolumePlane : (volume : Measure Plane).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure

/-- The quadratic potential of the oscillator in `sec:WNsetting`. -/
def quadraticPotential (z : Plane) : ℝ := z.1 ^ 2 + z.2 ^ 2

/-- The plane Laplacian on Schwartz functions in `eq:norm2`. -/
def planeLaplacian (f : Schwartz) : Schwartz :=
  timeDeriv (timeDeriv f) + spaceDeriv (spaceDeriv f)

/-- Coordinate multi-indices through order `n`, as in `eq:SobWe`. -/
def derivativeMultiIndices (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun α => α.1 + α.2 ≤ n)

namespace Schwartz

/-- The finite sum of squared L² norms of coordinate derivatives in `eq:SobWe`. -/
def derivativeNormSq (n : ℕ) (f : Schwartz) : ℝ :=
  ∑ α ∈ derivativeMultiIndices n, ‖(partialDeriv α f).toLp 2 volume‖ ^ 2

end Schwartz

/-- The potential has the literal coordinate formula from `sec:WNsetting`. -/
theorem quadraticPotential_apply (z : Plane) :
    quadraticPotential z = z.1 ^ 2 + z.2 ^ 2 := rfl

/-- The Laplacian is the sum of the coordinate second derivatives (`eq:norm2`). -/
theorem planeLaplacian_apply (f : Schwartz) :
    planeLaplacian f = timeDeriv (timeDeriv f) + spaceDeriv (spaceDeriv f) := rfl

/-- Membership means that total derivative order is at most `n` (`eq:SobWe`). -/
theorem mem_derivativeMultiIndices (n : ℕ) (α : ℕ × ℕ) :
    α ∈ derivativeMultiIndices n ↔ α.1 + α.2 ≤ n := by
  simp only [derivativeMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The fourth-order indices are exactly the approved indices in `eq:SobWe`. -/
theorem derivativeMultiIndices_four : derivativeMultiIndices 4 = sobolevMultiIndices := rfl

/-- The time coordinate has temperate growth for the weights in `eq:SobWe`. -/
@[fun_prop] theorem hasTemperateGrowth_fst :
    (fun z : Plane => z.1).HasTemperateGrowth :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth

/-- The space coordinate has temperate growth for the weights in `eq:SobWe`. -/
@[fun_prop] theorem hasTemperateGrowth_snd :
    (fun z : Plane => z.2).HasTemperateGrowth :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasTemperateGrowth

/-- The oscillator potential has temperate growth (`eq:HermiteEV`). -/
@[fun_prop] theorem hasTemperateGrowth_quadraticPotential :
    quadraticPotential.HasTemperateGrowth :=
  hasTemperateGrowth_fst.pow 2 |>.add (hasTemperateGrowth_snd.pow 2)

/-- The polynomial potential is differentiable (`eq:HermiteEV`). -/
@[fun_prop] theorem differentiable_quadraticPotential : Differentiable ℝ quadraticPotential :=
  hasTemperateGrowth_quadraticPotential.1.differentiable (by simp)

/-- Directional derivatives commute on plane Schwartz functions (`eq:SobWe`). -/
theorem lineDerivOp_commute (v w : Plane) :
    Function.Commute (lineDerivOp v : Schwartz → Schwartz) (lineDerivOp w) := by
  intro f
  ext z
  -- Evaluate the second Fréchet derivative in the two directions.
  have hd (u : Plane) :
      fderiv ℝ (lineDerivOp u f) z = (fderiv ℝ (fderiv ℝ f) z).flip u := by
    change fderiv ℝ (fun y => (fderiv ℝ f y) u) z = _
    rw [fderiv_clm_apply (((f.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) z) (differentiableAt_const u)]
    rw [(hasFDerivAt_const u z).fderiv, ContinuousLinearMap.comp_zero, zero_add]
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, hd]
  exact (f.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp) v w

/-- The two coordinate derivatives commute in the order used in `eq:SobWe`. -/
theorem timeDeriv_comp_spaceDeriv (f : Schwartz) :
    timeDeriv (spaceDeriv f) = spaceDeriv (timeDeriv f) :=
  lineDerivOp_commute (1, 0) (0, 1) f

/-- A directional derivative expands into the two coordinate derivatives
of a partial derivative (`eq:SobWe`). -/
theorem partialDeriv_lineDerivOp (α : ℕ × ℕ) (v : Plane) (f : Schwartz) :
    partialDeriv α (lineDerivOp v f) =
      v.1 • partialDeriv (α.1 + 1, α.2) f +
        v.2 • partialDeriv (α.1, α.2 + 1) f := by
  have ht : timeDeriv = (lineDerivOp ((1, 0) : Plane) : Schwartz → Schwartz) := rfl
  have hx : spaceDeriv = (lineDerivOp ((0, 1) : Plane) : Schwartz → Schwartz) := rfl
  have hcomm := lineDerivOp_commute ((1, 0) : Plane) ((0, 1) : Plane)
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  -- Commute the direction past the coordinate iterates before expanding it.
  have htv := (lineDerivOp_commute ((1, 0) : Plane) v).iterate_left α.1
  have hxv := (lineDerivOp_commute ((0, 1) : Plane) v).iterate_left α.2
  rw [partialDeriv, ht, hx, hxv, htv]
  conv_lhs => rw [hv]
  rw [lineDerivOp_left_add, lineDerivOp_left_smul, lineDerivOp_left_smul]
  congr 1
  · simp only [partialDeriv, ht, hx, Function.iterate_succ_apply']
  · simp only [partialDeriv, ht, hx, Function.iterate_succ_apply',
      (hcomm.iterate_left α.1).eq]

/-- The polynomial product rule on Schwartz functions, with the temperate-growth
guard retained (`eq:SobWe`). -/
theorem lineDeriv_smulLeftCLM_apply (v : Plane) (p : Plane → ℝ)
    (hp : p.HasTemperateGrowth) (f : Schwartz) (z : Plane) :
    lineDerivOp v (SchwartzMap.smulLeftCLM ℝ p f) z =
      p z * lineDerivOp v f z + fderiv ℝ p z v * f z := by
  change fderiv ℝ (SchwartzMap.smulLeftCLM ℝ p f) z v = _
  rw [show (SchwartzMap.smulLeftCLM ℝ p f : Plane → ℝ) = (fun y => p y * f y) from
    funext (fun y => SchwartzMap.smulLeftCLM_apply_apply hp f y)]
  rw [fderiv_fun_mul (hp.1.differentiable (by simp)).differentiableAt f.differentiableAt]
  simp only [add_apply, smul_apply, smul_eq_mul]
  exact congrArg (p z * (lineDerivOp v f) z + ·) (mul_comm _ _)

/-- The product rule as an identity of Schwartz functions (`eq:SobWe`). -/
theorem lineDeriv_smulLeftCLM (v : Plane) (p dp : Plane → ℝ)
    (hp : p.HasTemperateGrowth) (hdp : dp.HasTemperateGrowth)
    (h : ∀ z, fderiv ℝ p z v = dp z) (f : Schwartz) :
    lineDerivOp v (SchwartzMap.smulLeftCLM ℝ p f) =
      SchwartzMap.smulLeftCLM ℝ p (lineDerivOp v f) + SchwartzMap.smulLeftCLM ℝ dp f := by
  ext z
  simp only [lineDeriv_smulLeftCLM_apply v p hp, add_apply,
    SchwartzMap.smulLeftCLM_apply_apply hp, SchwartzMap.smulLeftCLM_apply_apply hdp,
    smul_eq_mul, h]

/-- Differentiating the oscillator potential gives its coordinate dot product
with twice the direction (`eq:SobWe`). -/
theorem fderiv_quadraticPotential (z v : Plane) :
    fderiv ℝ quadraticPotential z v = 2 * (z.1 * v.1 + z.2 * v.2) := by
  unfold quadraticPotential
  rw [fderiv_fun_add (by fun_prop) (by fun_prop),
    fderiv_fun_pow 2 (by fun_prop), fderiv_fun_pow 2 (by fun_prop)]
  simp only [fderiv_fst, fderiv_snd, add_apply,
    smul_apply, smul_eq_mul, Nat.cast_ofNat, nsmul_eq_mul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Nat.reduceSub, pow_one]
  change 2 * z.1 * v.1 + 2 * z.2 * v.2 = _
  ring

/-- The derivative of the squared potential used in weighted integration by
parts (`eq:SobWe`). -/
theorem fderiv_quadraticPotential_sq (z v : Plane) :
    fderiv ℝ (fun y : Plane => quadraticPotential y ^ 2) z v =
      4 * quadraticPotential z * (z.1 * v.1 + z.2 * v.2) := by
  rw [fderiv_fun_pow 2 (by fun_prop)]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, fderiv_quadraticPotential]
  ring

/-- The differentiated coordinate weight in the twice-integrated identity
(`eq:SobWe`); `isTime = true` selects the first coordinate. -/
theorem fderiv_quadraticPotential_coordinate (z v : Plane) (isTime : Bool) :
    fderiv ℝ (fun y : Plane => 4 * quadraticPotential y *
      (if isTime then y.1 else y.2)) z v =
      8 * (z.1 * v.1 + z.2 * v.2) * (if isTime then z.1 else z.2) +
        4 * quadraticPotential z * (if isTime then v.1 else v.2) := by
  cases isTime <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    rw [fderiv_fun_mul (by fun_prop) (by fun_prop), fderiv_const_mul (by fun_prop)]
  · simp only [fderiv_snd, add_apply, smul_apply, smul_eq_mul, fderiv_quadraticPotential,
      ContinuousLinearMap.coe_snd']
    ring
  · simp only [fderiv_fst, add_apply, smul_apply, smul_eq_mul, fderiv_quadraticPotential,
      ContinuousLinearMap.coe_fst']
    ring

/-- Multiplication by the chosen coordinate has the usual derivative rule
(`eq:SobWe`); `isTime = true` selects time. -/
theorem lineDeriv_coordinate_mul (isTime : Bool) (f : Schwartz) :
    lineDerivOp (if isTime then ((1, 0) : Plane) else (0, 1))
        (SchwartzMap.smulLeftCLM ℝ (fun z : Plane => if isTime then z.1 else z.2) f) =
      SchwartzMap.smulLeftCLM ℝ (fun z : Plane => if isTime then z.1 else z.2)
        (lineDerivOp (if isTime then ((1, 0) : Plane) else (0, 1)) f) + f := by
  have hgrowth : (fun z : Plane => if isTime then z.1 else z.2).HasTemperateGrowth := by
    cases isTime
    · exact hasTemperateGrowth_snd
    · exact hasTemperateGrowth_fst
  ext z
  rw [lineDeriv_smulLeftCLM_apply _ _ hgrowth]
  have hx : fderiv ℝ (fun z : Plane => if isTime then z.1 else z.2) z
      (if isTime then (1, 0) else (0, 1)) = 1 := by
    cases isTime
    · change fderiv ℝ Prod.snd z (0, 1) = 1
      rw [fderiv_snd]
      rfl
    · change fderiv ℝ Prod.fst z (1, 0) = 1
      rw [fderiv_fst]
      rfl
  rw [hx]
  simp only [add_apply, SchwartzMap.smulLeftCLM_apply_apply hgrowth, smul_eq_mul, one_mul]

/-- The coordinate product rule for the oscillator potential (`eq:SobWe`);
`isTime = true` selects time. -/
theorem lineDeriv_quadraticPotential_mul (isTime : Bool) (f : Schwartz) :
    lineDerivOp (if isTime then ((1, 0) : Plane) else (0, 1))
        (SchwartzMap.smulLeftCLM ℝ quadraticPotential f) =
      SchwartzMap.smulLeftCLM ℝ quadraticPotential
        (lineDerivOp (if isTime then ((1, 0) : Plane) else (0, 1)) f) +
      (2 : ℝ) • SchwartzMap.smulLeftCLM ℝ
        (fun z : Plane => if isTime then z.1 else z.2) f := by
  have hgrowth : (fun z : Plane => if isTime then z.1 else z.2).HasTemperateGrowth := by
    cases isTime
    · exact hasTemperateGrowth_snd
    · exact hasTemperateGrowth_fst
  ext z
  rw [lineDeriv_smulLeftCLM_apply _ _ hasTemperateGrowth_quadraticPotential]
  simp only [add_apply, smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_quadraticPotential,
    SchwartzMap.smulLeftCLM_apply_apply hgrowth, fderiv_quadraticPotential]
  cases isTime <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] <;> ring

namespace Schwartz

/-- The finite derivative sum is its displayed formula in `eq:SobWe`. -/
theorem derivativeNormSq_eq_sum (n : ℕ) (f : Schwartz) :
    derivativeNormSq n f =
      ∑ α ∈ derivativeMultiIndices n, ‖(partialDeriv α f).toLp 2 volume‖ ^ 2 := rfl

/-- Fourth-order derivative energy equals the approved sum in `eq:SobWe`. -/
theorem derivativeNormSq_four (f : Schwartz) :
    derivativeNormSq 4 f = ∑ α ∈ sobolevMultiIndices, ‖(partialDeriv α f).toLp 2 volume‖ ^ 2 :=
  rfl

/-- The finite derivative sum is nonnegative (`eq:SobWe`). -/
theorem derivativeNormSq_nonneg (n : ℕ) (f : Schwartz) : 0 ≤ derivativeNormSq n f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Any included derivative is bounded by the finite sum (`eq:SobWe`). -/
theorem norm_sq_partialDeriv_le_derivativeNormSq (n : ℕ) (f : Schwartz) (α : ℕ × ℕ)
    (hα : α.1 + α.2 ≤ n) :
    ‖(partialDeriv α f).toLp 2 volume‖ ^ 2 ≤ derivativeNormSq n f :=
  Finset.single_le_sum (fun β _ => sq_nonneg ‖(partialDeriv β f).toLp 2 volume‖)
    ((mem_derivativeMultiIndices n α).mpr hα)

/-- Increasing the permitted derivative order increases the sum (`eq:SobWe`). -/
theorem derivativeNormSq_mono (n k : ℕ) (hn : n ≤ k) (f : Schwartz) :
    derivativeNormSq n f ≤ derivativeNormSq k f := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro α hα
    exact (mem_derivativeMultiIndices k α).mpr (((mem_derivativeMultiIndices n α).mp hα).trans hn)
  · intro α _ _
    exact sq_nonneg _

/-- The eighth-degree coordinate weight in `eq:SobWe` is integrable on Schwartz tests. -/
theorem integrable_weight (f : Schwartz) :
    Integrable (fun z => (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) volume :=
  schwartz_integrable_weight_sq _ (hasTemperateGrowth_fst.pow 8 |>.add
    (hasTemperateGrowth_snd.pow 8)) f

/-- Every Schwartz test has a finite value of the weighted expression in `eq:SobWe`. -/
theorem exists_hasWeightedSobolevNormSq (f : Schwartz) :
    ∃ E : ℝ, HasWeightedSobolevNormSq f E :=
  ⟨_, integrable_weight f, rfl⟩

end Schwartz

namespace HasWeightedSobolevNormSq

/-- The approved weighted expression agrees with the named derivative sum
for the same test and value (`eq:SobWe`). -/
theorem iff_derivativeNormSq (f : Schwartz) (E : ℝ) :
    HasWeightedSobolevNormSq f E ↔
      Integrable (fun z => (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) volume ∧
        E = Schwartz.derivativeNormSq 4 f + ∫ z, (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2 := by
  rfl

/-- The weighted expression has a unique value for each test (`eq:SobWe`). -/
theorem unique {f : Schwartz} {E E' : ℝ}
    (h : HasWeightedSobolevNormSq f E) (h' : HasWeightedSobolevNormSq f E') : E = E' :=
  h.2.trans h'.2.symm

/-- The weighted expression is nonnegative (`eq:SobWe`). -/
theorem nonneg {f : Schwartz} {E : ℝ} (h : HasWeightedSobolevNormSq f E) : 0 ≤ E := by
  rw [(iff_derivativeNormSq f E).mp h |>.2]
  exact add_nonneg (Schwartz.derivativeNormSq_nonneg 4 f)
    (integral_nonneg (fun z => mul_nonneg (add_nonneg (by positivity) (by positivity))
      (sq_nonneg (f z))))

end HasWeightedSobolevNormSq

end HermiteSobolev
