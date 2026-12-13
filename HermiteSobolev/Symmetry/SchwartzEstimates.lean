module

public import HermiteSobolev.Space.SchwartzCalculus
public import HermiteSobolev.Measure.AffineTransport
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Coordinate estimates for Schwartz affine actions

Finite directional derivatives expand in the coordinate derivatives. Their squared
L² norms and the polynomial weight are finite on the Schwartz core. These are the
core estimates for `sec:WNsetting`, `eq:SobWe`, and `S7`.
-/

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory LineDeriv
open scoped SchwartzMap

namespace SchwartzAction

private theorem derivativeEnergy_lineDeriv_le (n : ℕ) (v : Plane) (f : Schwartz) :
    Schwartz.derivativeNormSq n (lineDerivOp v f) ≤
      ((derivativeMultiIndices n).card * (2 * (v.1 ^ 2 + v.2 ^ 2))) * Schwartz.derivativeNormSq (n + 1) f := by
  -- Expand a direction in the two coordinates, then use the squared triangle inequality.
  have hterm (α : ℕ × ℕ) (hα : α ∈ derivativeMultiIndices n) :
      ‖(partialDeriv α (lineDerivOp v f)).toLp 2 volume‖ ^ 2 ≤
        (2 * (v.1 ^ 2 + v.2 ^ 2)) * Schwartz.derivativeNormSq (n + 1) f := by
    let g := (partialDeriv (α.1 + 1, α.2) f).toLp 2 volume
    let h := (partialDeriv (α.1, α.2 + 1) f).toLp 2 volume
    have hn : ‖v.1 • g + v.2 • h‖ ≤ |v.1| * ‖g‖ + |v.2| * ‖h‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (v.1 • g) (v.2 • h)
    have hg : ‖g‖ ^ 2 ≤ Schwartz.derivativeNormSq (n + 1) f :=
      Schwartz.norm_sq_partialDeriv_le_derivativeNormSq _ f _ (by have := (mem_derivativeMultiIndices n α).mp hα; omega)
    have hh : ‖h‖ ^ 2 ≤ Schwartz.derivativeNormSq (n + 1) f :=
      Schwartz.norm_sq_partialDeriv_le_derivativeNormSq _ f _ (by have := (mem_derivativeMultiIndices n α).mp hα; omega)
    rw [partialDeriv_lineDerivOp]
    change ‖(SchwartzMap.toLpCLM ℝ ℝ 2 volume) (_ + _)‖ ^ 2 ≤ _
    rw [map_add, map_smul, map_smul]
    calc
      ‖v.1 • g + v.2 • h‖ ^ 2 ≤ (|v.1| * ‖g‖ + |v.2| * ‖h‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ 2 * (v.1 ^ 2 * ‖g‖ ^ 2 + v.2 ^ 2 * ‖h‖ ^ 2) := by
        nlinarith only [sq_nonneg (|v.1| * ‖g‖ - |v.2| * ‖h‖), sq_abs v.1, sq_abs v.2]
      _ ≤ (2 * (v.1 ^ 2 + v.2 ^ 2)) * Schwartz.derivativeNormSq (n + 1) f := by
        nlinarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg v.1),
          mul_le_mul_of_nonneg_left hh (sq_nonneg v.2)]
  calc
    _ ≤ ∑ _α ∈ derivativeMultiIndices n,
        (2 * (v.1 ^ 2 + v.2 ^ 2)) * Schwartz.derivativeNormSq (n + 1) f :=
      Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Finite directional derivatives are bounded by the coordinate sum (`S7`). -/
theorem exists_iteratedLineDeriv_bound {n : ℕ} (m : Fin n → Plane) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Schwartz,
      ‖(iteratedLineDerivOp m f).toLp 2 volume‖ ^ 2 ≤ C * Schwartz.derivativeNormSq n f := by
  induction n with
  | zero =>
    refine ⟨1, zero_lt_one, fun f => ?_⟩
    simpa only [iteratedLineDerivOp_fin_zero, one_mul, partialDeriv,
      Function.iterate_zero, id_eq] using
      Schwartz.norm_sq_partialDeriv_le_derivativeNormSq 0 f (0, 0) (by rfl)
  | succ n ih =>
    obtain ⟨C, hC, hbound⟩ := ih (Fin.init m)
    let B : ℝ := (derivativeMultiIndices n).card * (2 * ((m (Fin.last n)).1 ^ 2 +
      (m (Fin.last n)).2 ^ 2))
    have hB : 0 ≤ B := by dsimp [B]; positivity
    refine ⟨C * (B + 1), mul_pos hC (by positivity), fun f => ?_⟩
    rw [iteratedLineDerivOp_succ_right]
    calc
      _ ≤ C * Schwartz.derivativeNormSq n (lineDerivOp (m (Fin.last n)) f) := hbound _
      _ ≤ C * (B * Schwartz.derivativeNormSq (n + 1) f) :=
        mul_le_mul_of_nonneg_left (derivativeEnergy_lineDeriv_le n _ f) hC.le
      _ ≤ _ := by
        have hE : 0 ≤ Schwartz.derivativeNormSq (n + 1) f :=
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        nlinarith only [mul_nonneg hC.le hE]

/-- Polynomial eighth-degree weights are integrable on Schwartz tests (`eq:SobWe`). -/
theorem integrable_weight (f : Schwartz) :
    Integrable (fun z => (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) volume :=
  Schwartz.integrable_weight f

/-- The L² norm squared is the integral of the pointwise square (`eq:SobWe`). -/
theorem integrable_sq_and_norm_toLp_sq (f : Schwartz) :
    Integrable (fun z => f z ^ 2) volume ∧ ‖f.toLp 2 volume‖ ^ 2 = ∫ z, f z ^ 2 :=
  let h := schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) f
  ⟨h.1, h.2.symm⟩

/-- Coordinate derivatives are words in the two coordinate directions (`eq:SobWe`). -/
theorem exists_partialDeriv_word (α : ℕ × ℕ) :
    ∃ m : Fin (α.1 + α.2) → Plane, ∀ f : Schwartz,
      partialDeriv α f = iteratedLineDerivOp m f := by
  rcases α with ⟨i, j⟩
  induction i with
  | zero =>
    refine ⟨fun _ => (0, 1), fun f => ?_⟩
    simp only [partialDeriv, Function.iterate_zero, id_eq, Nat.zero_add,
      iteratedLineDerivOp_const_eq_iter_lineDerivOp]
    rfl
  | succ i ih =>
    obtain ⟨m, hm⟩ := ih
    change ∃ m : Fin (i + 1 + j) → Plane, ∀ f : Schwartz,
      partialDeriv (i + 1, j) f = iteratedLineDerivOp m f
    rw [show i + 1 + j = (i + j) + 1 by omega]
    refine ⟨Fin.cons (1, 0) m, fun f => ?_⟩
    rw [iteratedLineDerivOp_succ_left]
    have hs : partialDeriv (i + 1, j) f = timeDeriv (partialDeriv (i, j) f) := by
      simp only [partialDeriv, Function.iterate_succ_apply']
    rw [hs, hm, Fin.cons_zero, Fin.tail_cons]
    rfl

/-- Enlarging the finite derivative sum increases it (`eq:SobWe`). -/
theorem derivativeEnergy_mono (n k : ℕ) (hn : n ≤ k) (f : Schwartz) :
    Schwartz.derivativeNormSq n f ≤ Schwartz.derivativeNormSq k f :=
  Schwartz.derivativeNormSq_mono n k hn f

/-- Affine precomposition is continuous on Schwartz space (`S7`). -/
def pullback (A : Plane ≃L[ℝ] Plane) (b : Plane) : Schwartz →L[ℝ] Schwartz :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A).comp
    (SchwartzMap.compSubConstCLM ℝ (-b))

/-- The affine pullback has its literal pointwise formula (`S7`). -/
theorem pullback_apply (A : Plane ≃L[ℝ] Plane) (b : Plane) (f : Schwartz) (z : Plane) :
    pullback A b f z = f (A z + b) := by
  change f (A z - -b) = _
  rw [sub_neg_eq_add]

/-- The directional chain rule for affine pullback (`S7`). -/
theorem lineDeriv_pullback (A : Plane ≃L[ℝ] Plane) (b v : Plane) (f : Schwartz) :
    lineDerivOp v (pullback A b f) = pullback A b (lineDerivOp (A v) f) := by
  ext z
  have hp : HasFDerivAt (fun z => A z + b) A.toContinuousLinearMap z :=
    A.toContinuousLinearMap.hasFDerivAt.add_const b
  change fderiv ℝ (pullback A b f) z v = _
  rw [show (pullback A b f : Plane → ℝ) = f ∘ (fun z => A z + b) by
    ext z; exact pullback_apply A b f z,
    ((f.hasFDerivAt (A z + b)).comp z hp).fderiv]
  rw [pullback_apply]
  rfl

/-- The affine chain rule replaces every direction by its linear image (`S7`). -/
theorem iteratedLineDeriv_pullback (A : Plane ≃L[ℝ] Plane) (b : Plane)
    {n : ℕ} (m : Fin n → Plane) (f : Schwartz) :
    iteratedLineDerivOp m (pullback A b f) =
      pullback A b (iteratedLineDerivOp (fun i => A (m i)) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left, ih, lineDeriv_pullback,
      iteratedLineDerivOp_succ_left]
    rfl

/-- Haar transport gives the integral formula for affine pullback (`S7`). -/
theorem integral_pullback (A : Plane ≃L[ℝ] Plane) (b : Plane)
    (g : Plane → ℝ) (hg : Continuous g) (hg_int : Integrable g volume) :
    Integrable (fun z => g (A z + b)) volume ∧
    (∫ z, g (A z + b)) =
      |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| * ∫ z, g z := by
  have hmap : (volume : Measure Plane).map (fun z => A z + b) =
      ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • volume := by
    simpa only [withDensity_one, mul_one, withDensity_const, one_smul] using
      MeasureTheory.Measure.map_affine_withDensity volume A b (fun _ => 1) measurable_const
  have hmeas : Measurable (fun z => A z + b) := by fun_prop
  have hint : Integrable g ((volume : Measure Plane).map (fun z => A z + b)) := by
    rw [hmap]
    exact hg_int.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hmeas.aemeasurable).mp hint, ?_⟩
  have hi := integral_map (μ := (volume : Measure Plane))
    (show Measurable (fun z => A z + b) from by fun_prop).aemeasurable
    hg.aestronglyMeasurable
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at hi
  exact hi.symm

/-- Affine transport controls the complete finite derivative sum (`S7`). -/
theorem exists_derivativeEnergy_pullback_bound (A : Plane ≃L[ℝ] Plane) (b : Plane) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Schwartz,
      Schwartz.derivativeNormSq 4 (pullback A b f) ≤ C * Schwartz.derivativeNormSq 4 f := by
  -- The coefficients of each finite chain-rule expansion depend only on the affine map.
  have hα (α : ℕ × ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ f : Schwartz,
      α ∈ derivativeMultiIndices 4 → ‖(partialDeriv α (pullback A b f)).toLp 2 volume‖ ^ 2 ≤
        C * Schwartz.derivativeNormSq 4 f := by
    obtain ⟨m, hm⟩ := exists_partialDeriv_word α
    obtain ⟨C, hC, hbound⟩ := exists_iteratedLineDeriv_bound (fun i => A (m i))
    let d := |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹|
    refine ⟨(d + 1) * C, mul_pos (by dsimp [d]; positivity) hC, fun f hα => ?_⟩
    rw [hm, iteratedLineDeriv_pullback, (integrable_sq_and_norm_toLp_sq _).2]
    simp_rw [pullback_apply]
    rw [integral_pullback A b (fun z => iteratedLineDerivOp (fun i => A (m i)) f z ^ 2)
      (by fun_prop) ((integrable_sq_and_norm_toLp_sq _).1) |>.2,
      ← (integrable_sq_and_norm_toLp_sq _).2]
    have hd : 0 ≤ d := abs_nonneg _
    have hE : 0 ≤ Schwartz.derivativeNormSq 4 f := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc
      _ ≤ d * (C * Schwartz.derivativeNormSq (α.1 + α.2) f) :=
        mul_le_mul_of_nonneg_left (hbound f) hd
      _ ≤ d * (C * Schwartz.derivativeNormSq 4 f) := by
        gcongr
        exact derivativeEnergy_mono _ _ ((mem_derivativeMultiIndices 4 α).mp hα) f
      _ ≤ _ := by nlinarith only [mul_nonneg hC.le hE]
  choose C hC hbound using hα
  refine ⟨(∑ α ∈ derivativeMultiIndices 4, C α) + 1, ?_, fun f => ?_⟩
  · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun α _ => (hC α).le)) zero_lt_one
  · calc
      _ ≤ ∑ α ∈ derivativeMultiIndices 4, C α * Schwartz.derivativeNormSq 4 f :=
        Finset.sum_le_sum (fun α hα => hbound α f hα)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

private theorem norm_pow_eight (x : ℝ) : ‖x‖ ^ 8 = x ^ 8 := by
  rw [← norm_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private theorem weight_le_norm (z : Plane) : z.1 ^ 8 + z.2 ^ 8 ≤ 2 * ‖z‖ ^ 8 := by
  rw [← norm_pow_eight z.1, ← norm_pow_eight z.2]
  have ht := pow_le_pow_left₀ (norm_nonneg z.1) (norm_fst_le z) 8
  have hx := pow_le_pow_left₀ (norm_nonneg z.2) (norm_snd_le z) 8
  linarith only [ht, hx]

private theorem norm_le_weight (z : Plane) : ‖z‖ ^ 8 ≤ z.1 ^ 8 + z.2 ^ 8 := by
  rw [← norm_pow_eight z.1, ← norm_pow_eight z.2, Prod.norm_def]
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

/-- The inverse affine map gives the transformed polynomial-weight bound (`S7`). -/
theorem exists_weight_pullback_bound (A : Plane ≃L[ℝ] Plane) (b : Plane) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Schwartz,
      Integrable (fun z => (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) volume ∧
      Integrable (fun z => (z.1 ^ 8 + z.2 ^ 8) * pullback A b f z ^ 2) volume ∧
      (∫ z, (z.1 ^ 8 + z.2 ^ 8) * pullback A b f z ^ 2) ≤
        C * (‖f.toLp 2 volume‖ ^ 2 + ∫ z, (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) := by
  let K : ℝ := ‖A.symm.toContinuousLinearMap‖ * (1 + ‖b‖)
  let B : ℝ := 256 * K ^ 8
  let d : ℝ := |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹|
  let p : Plane → ℝ := fun w => (A.symm (w - b)).1 ^ 8 + (A.symm (w - b)).2 ^ 8
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hd : 0 ≤ d := abs_nonneg _
  have hp : p.HasTemperateGrowth := by
    have hinv := A.symm.hasTemperateGrowth.comp
      (Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const b))
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth.comp hinv).pow 8 |>.add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasTemperateGrowth.comp hinv).pow 8)
  -- Bound the old coordinate by the inverse linear map and the translated coordinate.
  have hweight (w : Plane) : p w ≤ B * (1 + (w.1 ^ 8 + w.2 ^ 8)) := by
    have hnorm : ‖A.symm (w - b)‖ ≤ K * (1 + ‖w‖) := by
      calc
        _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖w - b‖ :=
          A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖A.symm.toContinuousLinearMap‖ * (‖w‖ + ‖b‖) := by
          gcongr; exact norm_sub_le w b
        _ ≤ _ := by
          dsimp [K]
          have := mul_nonneg (norm_nonneg b) (norm_nonneg w)
          nlinarith only [norm_nonneg A.symm.toContinuousLinearMap,
            mul_nonneg (norm_nonneg A.symm.toContinuousLinearMap) this]
    calc
      p w ≤ 2 * ‖A.symm (w - b)‖ ^ 8 := weight_le_norm _
      _ ≤ 2 * (K * (1 + ‖w‖)) ^ 8 := by gcongr
      _ ≤ 2 * K ^ 8 * (128 * (1 + ‖w‖ ^ 8)) := by
        rw [mul_pow]
        have := add_pow_le (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg w) 8
        norm_num only [Nat.reduceSub, Nat.reducePow, one_pow] at this
        nlinarith only [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * K ^ 8)]
      _ ≤ _ := by
        dsimp [B]
        nlinarith only [mul_le_mul_of_nonneg_left (norm_le_weight w)
          (by positivity : 0 ≤ 256 * K ^ 8)]
  refine ⟨d * B + 1, by positivity, fun f =>
    ⟨integrable_weight f, integrable_weight (pullback A b f), ?_⟩⟩
  -- Change variables before comparing the transformed weight with the original one.
  have hchange : (∫ z, (z.1 ^ 8 + z.2 ^ 8) * pullback A b f z ^ 2) =
      d * ∫ w, p w * f w ^ 2 := by
    have heq (z : Plane) : (z.1 ^ 8 + z.2 ^ 8) * pullback A b f z ^ 2 =
        p (A z + b) * f (A z + b) ^ 2 := by
      simp only [pullback_apply, p, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
    simp_rw [heq]
    exact (integral_pullback A b _ (hp.1.continuous.mul (f.continuous.pow 2))
      (schwartz_integrable_weight_sq p hp f)).2
  have hsum := ((f.memLp 2 volume).integrable_sq).add (integrable_weight f)
  have hmajor : Integrable (fun w => B * (1 + (w.1 ^ 8 + w.2 ^ 8)) * f w ^ 2) volume := by
    convert hsum.const_mul B using 1
    ext w
    simp only [Pi.add_apply]
    ring
  have hbound := integral_mono (schwartz_integrable_weight_sq p hp f) hmajor (fun w =>
    mul_le_mul_of_nonneg_right (hweight w) (sq_nonneg (f w)))
  have hintegral : (∫ w, B * (1 + (w.1 ^ 8 + w.2 ^ 8)) * f w ^ 2) =
      B * (‖f.toLp 2 volume‖ ^ 2 + ∫ w, (w.1 ^ 8 + w.2 ^ 8) * f w ^ 2) := by
    rw [(integrable_sq_and_norm_toLp_sq f).2,
      ← integral_add (f.memLp 2 volume).integrable_sq (integrable_weight f),
      ← integral_const_mul]
    congr 1
    ext w
    ring
  rw [hintegral] at hbound
  rw [hchange]
  have hnonneg : 0 ≤ ‖f.toLp 2 volume‖ ^ 2 +
      ∫ w, (w.1 ^ 8 + w.2 ^ 8) * f w ^ 2 := by
    exact add_nonneg (sq_nonneg _) (integral_nonneg (fun _ => by positivity))
  nlinarith only [mul_le_mul_of_nonneg_left hbound hd, hnonneg]

private theorem derivativeEnergy_smul (n : ℕ) (c : ℝ) (f : Schwartz) :
    Schwartz.derivativeNormSq n (c • f) = c ^ 2 * Schwartz.derivativeNormSq n f := by
  unfold Schwartz.derivativeNormSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  obtain ⟨m, hm⟩ := exists_partialDeriv_word α
  rw [hm, hm, iteratedLineDerivOp_smul]
  change ‖(SchwartzMap.toLpCLM ℝ ℝ 2 volume) (c • _)‖ ^ 2 = _
  rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rfl

private theorem integral_weight_smul (c : ℝ) (f : Schwartz) :
    Integrable (fun z => (z.1 ^ 8 + z.2 ^ 8) * (c • f) z ^ 2) volume ∧
    Integrable (fun z => (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) volume ∧
    (∫ z, (z.1 ^ 8 + z.2 ^ 8) * (c • f) z ^ 2) =
      c ^ 2 * ∫ z, (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2 := by
  refine ⟨integrable_weight (c • f), integrable_weight f, ?_⟩
  calc
    _ = ∫ z, c ^ 2 * ((z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => by simp only [smul_apply, smul_eq_mul]; ring)
    _ = _ := integral_const_mul _ _

/-- The affine core estimate, including a nonzero scalar amplitude (`S7`). -/
theorem exists_scaled_pullback_bound (A : Plane ≃L[ℝ] Plane) (b : Plane)
    (c : ℝ) (hc : c ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Schwartz) (E E' : ℝ),
      HasWeightedSobolevNormSq f E → HasWeightedSobolevNormSq (c • pullback A b f) E' →
        E' ≤ C * E := by
  obtain ⟨D, hD, hderiv⟩ := exists_derivativeEnergy_pullback_bound A b
  obtain ⟨W, hW, hweight⟩ := exists_weight_pullback_bound A b
  refine ⟨c ^ 2 * (D + W), mul_pos (sq_pos_of_ne_zero hc) (add_pos hD hW), ?_⟩
  intro f E E' hf hf'
  have hE : E = Schwartz.derivativeNormSq 4 f + ∫ z, (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2 := hf.2
  have hE' : E' = c ^ 2 * (Schwartz.derivativeNormSq 4 (pullback A b f) +
      ∫ z, (z.1 ^ 8 + z.2 ^ 8) * pullback A b f z ^ 2) := by
    calc
      E' = Schwartz.derivativeNormSq 4 (c • pullback A b f) +
          ∫ z, (z.1 ^ 8 + z.2 ^ 8) * (c • pullback A b f) z ^ 2 := hf'.2
      _ = _ := by rw [derivativeEnergy_smul, (integral_weight_smul c _).2.2, mul_add]
  have hnonneg : 0 ≤ ∫ z, (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2 :=
    integral_nonneg (fun _ => by positivity)
  have hnorm : ‖f.toLp 2 volume‖ ^ 2 ≤ Schwartz.derivativeNormSq 4 f := by
    simpa only [partialDeriv, Function.iterate_zero, id_eq] using
      Schwartz.norm_sq_partialDeriv_le_derivativeNormSq 4 f (0, 0) (by norm_num)
  have hd : Schwartz.derivativeNormSq 4 (pullback A b f) ≤ D * E :=
    (hderiv f).trans (mul_le_mul_of_nonneg_left
      (by rw [hE]; exact le_add_of_nonneg_right hnonneg) hD.le)
  have hw : (∫ z, (z.1 ^ 8 + z.2 ^ 8) * pullback A b f z ^ 2) ≤ W * E :=
    (hweight f).2.2.trans (mul_le_mul_of_nonneg_left
      (by rw [hE]; exact add_le_add hnorm le_rfl) hW.le)
  rw [hE']
  calc
    _ ≤ c ^ 2 * (D * E + W * E) :=
      mul_le_mul_of_nonneg_left (add_le_add hd hw) (sq_nonneg c)
    _ = _ := by ring

end SchwartzAction

/-- Every Schwartz test has the finite weighted norm in `eq:SobWe`. -/
theorem exists_hasWeightedSobolevNormSq (f : Schwartz) :
    ∃ E : ℝ, HasWeightedSobolevNormSq f E :=
  Schwartz.exists_hasWeightedSobolevNormSq f

end HermiteSobolev
