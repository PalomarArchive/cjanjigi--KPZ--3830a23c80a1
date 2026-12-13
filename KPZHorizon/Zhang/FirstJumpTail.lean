module

public import KPZHorizon.Zhang.Model
public import PathLaws.Polymer.StationaryOneLevel.LocalizationAux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The absolute-coordinate first-jump tail

Z, `eq:first-jump-tail` and `eq:first-jump-derivative`, at terminal level one.
The tail integrals below retain their integrability and positivity guards.
-/

open MeasureTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology NNReal

namespace KPZHorizon.Zhang

/-- Translating the first jump to its absolute position gives the positive
tail integral with the printed reference normalization; Z, `eq:first-jump-tail`. -/
theorem first_jump_tail {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : ℝ≥0) (x : ℝ) :
    IntegrableOn (fun t => Real.exp (β.val * (environment M ε 0 t - t)) *
      Z M ε t 1) (Ioi x) ∧
    0 < (∫ t in Ioi x, Real.exp (β.val * (environment M ε 0 t - t)) * Z M ε t 1) ∧
    Z M ε x 0 = Real.exp (-β.val * environment M ε 0 x + β.val * x) *
      ∫ t in Ioi x, Real.exp (β.val * (environment M ε 0 t - t)) * Z M ε t 1 := by
  let f := fun t => Real.exp (β.val * (environment M ε 0 t - t)) * Z M ε t 1
  let C := Real.exp (-β.val * environment M ε 0 x + β.val * x)
  have hC : 0 < C := Real.exp_pos _
  obtain ⟨hi, hz⟩ := first_jump_formula_provider M ε x
  -- The reference density has already cancelled its rate in the relative formula.
  have hfactor (s : ℝ) : Real.exp (β.val *
      (environment M ε 1 (x + s) + environment M ε 0 (x + s) -
        environment M ε 0 x - s)) = C * f (x + s) := by
    dsimp only [C, f]
    rw [(terminal_level_provider M ε (x + s)).1, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hfactor] at hi hz
  have hshift : IntegrableOn (fun s => f (x + s)) (Ioi 0) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hC.ne') _).mp hi
  -- Translation preserves Lebesgue measure and sends s > 0 to t > x.
  have hpre : (fun s : ℝ => x + s) ⁻¹' Ioi x = Ioi 0 := by
    ext s
    simp only [mem_preimage, mem_Ioi, lt_add_iff_pos_right]
  have hmp := measurePreserving_add_left (volume : Measure ℝ) x
  have hemb := (MeasurableEquiv.addLeft x).measurableEmbedding
  have htail : IntegrableOn f (Ioi x) :=
    (hmp.integrableOn_comp_preimage hemb).mp (by
      simpa only [hpre, Function.comp_def] using hshift)
  have htranslate : (∫ s in Ioi 0, f (x + s)) = ∫ t in Ioi x, f t := by
    simpa only [hpre] using hmp.setIntegral_preimage_emb hemb f (Ioi x)
  rw [integral_const_mul, htranslate] at hz
  have hpos : 0 < ∫ t in Ioi x, f t :=
    (mul_pos_iff_of_pos_left hC).mp
      (hz ▸ (partition_pos_provider M ε x 0 fullCutoff (zeroTilt β)).2)
  exact ⟨htail, hpos, hz⟩

/-- The free energy is the logarithm of the same positive absolute-coordinate
tail, together with its boundary term; Z, `eq:first-jump-tail`. -/
theorem first_jump_free_energy {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : ℝ≥0) (x : ℝ) :
    IntegrableOn (fun t => Real.exp (β.val * (environment M ε 0 t - t)) *
      Z M ε t 1) (Ioi x) ∧
    0 < (∫ t in Ioi x, Real.exp (β.val * (environment M ε 0 t - t)) * Z M ε t 1) ∧
    F M ε x 0 = -environment M ε 0 x + x + β.val⁻¹ *
      Real.log (∫ t in Ioi x, Real.exp (β.val * (environment M ε 0 t - t)) *
        Z M ε t 1) := by
  obtain ⟨hi, hp, hz⟩ := first_jump_tail M ε x
  refine ⟨hi, hp, ?_⟩
  rw [F, hz, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]
  field_simp [β.property.ne']

/-- Differentiating the moving lower endpoint of the first-jump tail gives
the negative endpoint weight; Z, `eq:first-jump-derivative`. -/
theorem first_jump_tail_hasDerivAt {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : ℝ≥0) (x : ℝ) :
    (∀ u, IntegrableOn (fun t => Real.exp (β.val * (environment M ε 0 t - t)) *
      Z M ε t 1) (Ioi u)) ∧
    HasDerivAt (fun u => ∫ t in Ioi u,
      Real.exp (β.val * (environment M ε 0 t - t)) * Z M ε t 1)
      (-(Real.exp (β.val * (environment M ε 0 x - x)) * Z M ε x 1)) x := by
  let f := fun t => Real.exp (β.val * (environment M ε 0 t - t)) * Z M ε t 1
  have hc : Continuous f := by
    dsimp only [f]
    simp_rw [fun t => (terminal_level_provider M ε t).1]
    exact (Real.continuous_exp.comp
      (((continuous_environment M ε 0).sub continuous_id).const_mul β.val)).mul
      (Real.continuous_exp.comp ((continuous_environment M ε 1).const_mul β.val))
  have hi (u : ℝ) : IntegrableOn f (Ioi u) := (first_jump_tail M ε u).1
  -- Subtract a finite-interval primitive from one fixed tail.
  have heq : (fun u => ∫ t in Ioi u, f t) =
      fun u => (∫ t in Ioi 0, f t) - ∫ t in (0 : ℝ)..u, f t := by
    funext u
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hi 0) (hi u)]
    ring
  refine ⟨hi, ?_⟩
  change HasDerivAt (fun u => ∫ t in Ioi u, f t) (-f x) x
  rw [heq]
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_sub _

/-- Differentiating the logarithmic tail formula yields the original ratio
`G`, with its positive denominator; Z, `eq:first-jump-derivative`. -/
theorem first_jump_free_energy_hasDerivAt {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : PositiveReal) (x : ℝ) :
    HasDerivAt (fun u => F M ⟨ε.val, ε.property.le⟩ u 0)
      (-noise M ε 0 x + 1 - G M ⟨ε.val, ε.property.le⟩ x / β.val) x := by
  let e : ℝ≥0 := ⟨ε.val, ε.property.le⟩
  let I := fun u => ∫ t in Ioi u,
    Real.exp (β.val * (environment M e 0 t - t)) * Z M e t 1
  have hp : 0 < I x := (first_jump_tail M e x).2.1
  have hI := (first_jump_tail_hasDerivAt M e x).2
  -- First differentiate the tail logarithm, then the explicit boundary terms.
  have hlog := (hI.log hp.ne').const_mul β.val⁻¹
  have hboundary := (environment_hasDerivAt (realMollifier_is_mollifier φ)
    M ε 0 x).neg.add (hasDerivAt_id x)
  have hd := hboundary.add hlog
  change HasDerivAt (fun u => -environment M e 0 u + u + β.val⁻¹ * Real.log (I u))
    (-noise M ε 0 x + 1 + β.val⁻¹ *
      (-(Real.exp (β.val * (environment M e 0 x - x)) * Z M e x 1) / I x)) x at hd
  have heq : (fun u => -environment M e 0 u + u + β.val⁻¹ * Real.log (I u)) =
      fun u => F M e u 0 := funext fun u => (first_jump_free_energy M e u).2.2.symm
  rw [heq] at hd
  -- The tail prefactor cancels, leaving exactly Z at level one divided by Z at level zero.
  have hcancel : Real.exp (β.val * (environment M e 0 x - x)) * Z M e x 0 = I x := by
    rw [(first_jump_tail M e x).2.2, ← mul_assoc, ← Real.exp_add]
    have he : β.val * (environment M e 0 x - x) +
        (-β.val * environment M e 0 x + β.val * x) = 0 := by ring
    rw [he, Real.exp_zero, one_mul]
  have hz : Z M e x 0 ≠ 0 :=
    (partition_pos_provider M e x 0 fullCutoff (zeroTilt β)).2.ne'
  change HasDerivAt (fun u => F M e u 0) (-noise M ε 0 x + 1 - G M e x / β.val) x
  convert hd using 1
  change -noise M ε 0 x + 1 - (Z M e x 1 / Z M e x 0) / β.val =
    -noise M ε 0 x + 1 + β.val⁻¹ *
      (-(Real.exp (β.val * (environment M e 0 x - x)) * Z M e x 1) / I x)
  rw [← hcancel]
  field_simp [β.property.ne', hz, (Real.exp_pos _).ne']
  ring

end KPZHorizon.Zhang
