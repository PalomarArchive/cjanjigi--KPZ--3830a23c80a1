module

public import PathLaws.Polymer.OCY.TodaEntranceEnergyShift
public import PathLaws.Polymer.OCY.TodaNormalizedRowLink

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PathLaws.Polymer.OCY

/-- The Section 8 entrance normalizer is the positive Whittaker value, by
`whittaker_value` and `entranceWeight`. -/
theorem entranceWeight_one_normalizer (N : ℕ) (x : TodaState N) (r : ℝ)
    (hr : whittaker_value N x r) :
    (∫⁻ u, entranceWeight N x 1 u) = ENNReal.ofReal r := by
  -- Convert the nonnegative integrable real weight to its Lebesgue integral.
  rw [hr.2.2, ofReal_integral_eq_lintegral_ofReal hr.1
    (ae_of_all _ fun u => le_of_lt (Real.exp_pos _))]
  congr 1
  funext u
  simp only [entranceWeight, neg_one_mul]

/-- The Section 8 entrance law has density normalized by any guarded
Whittaker value, using `entranceWeight_one_normalizer`. -/
theorem entranceLaw_one_density (N : ℕ) (x : TodaState N) (r : ℝ)
    (hr : whittaker_value N x r) :
    entranceLaw N x 1 = (volume : Measure (TriangleCoordinates N)).withDensity
      (fun u => (ENNReal.ofReal r)⁻¹ * entranceWeight N x 1 u) := by
  -- Move the reciprocal normalizer into the measurable density.
  rw [entranceLaw, entranceWeight_one_normalizer N x r hr]
  have hf : (fun u => (ENNReal.ofReal r)⁻¹ * entranceWeight N x 1 u) =
      (ENNReal.ofReal r)⁻¹ • entranceWeight N x 1 := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf, withDensity_smul _ (measurable_entranceWeight N x 1)]

/-- The conditional entrance laws form a measurable Markov kernel, as given
by the Section 8 density in `entranceLaw_one_density`. -/
theorem exists_entranceLaw_kernel (N : ℕ) :
    ∃ κ : Kernel (TodaState N) (TriangleCoordinates N), IsMarkovKernel κ ∧
      ∀ y, κ y = entranceLaw N y 1 := by
  classical
  obtain ⟨ψ, hψ, hψsmooth⟩ := exists_smooth_whittaker_values N
  let f : TodaState N × TriangleCoordinates N → ℝ≥0∞ := fun p =>
    (ENNReal.ofReal (ψ p.1))⁻¹ * entranceWeight N p.1 1 p.2
  -- The positive Whittaker normalizer and triangular weight are jointly measurable.
  have hf : Measurable f := by
    have hw : Measurable (fun p : TodaState N × TriangleCoordinates N =>
        entranceWeight N p.1 1 p.2) := by
      unfold entranceWeight
      exact (Real.continuous_exp.comp
        ((contDiff_whittaker_energy N).continuous.const_mul (-1))).measurable.ennreal_ofReal
    exact (hψsmooth.continuous.measurable.comp measurable_fst).ennreal_ofReal.inv.mul hw
  let κ : Kernel (TodaState N) (TriangleCoordinates N) :=
    Kernel.withDensity (Kernel.const _ volume) (fun y u => f (y, u))
  have hκ (y) : κ y = entranceLaw N y 1 := by
    rw [Kernel.withDensity_apply _ hf, entranceLaw_one_density N y (ψ y) (hψ y)]
    rfl
  -- Each normalized density has mass one, including the empty triangle.
  have hmarkov : IsMarkovKernel κ := ⟨fun y => by
    rw [hκ]
    exact entranceLaw_probability N y 1 zero_lt_one⟩
  exact ⟨κ, hmarkov, hκ⟩

/-- The last-row density in O'Connell, Section 8, is strictly positive and
integrates to one, by `whittaker_value_succ_integral`. -/
theorem entrance_last_row_density (N : ℕ) (x : TodaState (N + 1))
    (ψ : TodaState N → ℝ) (hψ : ∀ y, whittaker_value N y (ψ y))
    (r : ℝ) (hr : whittaker_value (N + 1) x r) :
    let ρ := fun y : TodaState N => Real.exp (-∑ i : Fin (N + 1),
      (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψ y / r
    (∀ y, 0 < ρ y) ∧ Integrable ρ ∧ (∫ y, ρ y) = 1 := by
  intro ρ
  -- The recursive Whittaker formula gives the mass and its integrability.
  obtain ⟨hi, he⟩ := whittaker_value_succ_integral N x ψ hψ r hr
  refine ⟨fun y => div_pos (mul_pos (Real.exp_pos _) (hψ y).2.1) hr.2.1,
    hi.div_const r, ?_⟩
  rw [integral_div, ← he, div_self (ne_of_gt hr.2.1)]

/-- The literal Section 8 last-row density is a probability measure, by
`entrance_last_row_density`. -/
theorem entrance_last_row_probability (N : ℕ) (x : TodaState (N + 1))
    (ψ : TodaState N → ℝ) (hψ : ∀ y, whittaker_value N y (ψ y))
    (r : ℝ) (hr : whittaker_value (N + 1) x r) :
    IsProbabilityMeasure ((volume : Measure (TodaState N)).withDensity (fun y =>
      ENNReal.ofReal (Real.exp (-∑ i : Fin (N + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψ y / r))) := by
  -- The real integral of the nonnegative density equals its nonnegative integral.
  have h := entrance_last_row_density N x ψ hψ r hr
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal h.2.1
      (ae_of_all _ fun y => le_of_lt (h.1 y)), h.2.2, ENNReal.ofReal_one]

/-- A kernel with the literal Section 8 row-link representation has the
normalized last-row density as its second marginal, as in
`exists_toda_row_link_kernel_equality`. -/
theorem entrance_last_row_of_link (N : ℕ) (x : TodaState (N + 1))
    (ψ : TodaState N → ℝ) (r : ℝ)
    (Λ : Kernel (TodaState (N + 1)) (TodaState (N + 1) × TodaState N))
    (hΛ : Λ x = ((volume : Measure (TodaState N)).withDensity (fun y => ENNReal.ofReal
      (Real.exp (-∑ i : Fin (N + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψ y / r))).map
      (fun y => (x, y))) :
    (Λ x).map Prod.snd = (volume : Measure (TodaState N)).withDensity (fun y =>
      ENNReal.ofReal (Real.exp (-∑ i : Fin (N + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψ y / r)) := by
  -- The link is supported on the fiber over x, so its second projection is y.
  rw [hΛ, Measure.map_map (by fun_prop) (by fun_prop)]
  change Measure.map id _ = _
  exact Measure.map_id

/-- O'Connell, Section 8: splitting off the last free row disintegrates the
zero-drift entrance triangle into the literal row-link density and the lower
entrance law. The formula includes the empty lower triangle. The proof uses
`triangleCoordinatesEquiv_measurePreserving` and `whittaker_energy_succ_split`. -/
theorem entrance_triangle_disintegration (N : ℕ) (x : TodaState (N + 1))
    (ψ : TodaState N → ℝ) (hψ : ∀ y, whittaker_value N y (ψ y))
    (r : ℝ) (hr : whittaker_value (N + 1) x r) :
    let ν := (volume : Measure (TodaState N)).withDensity (fun y => ENNReal.ofReal
      (Real.exp (-∑ i : Fin (N + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψ y / r))
    ∃ κ : Kernel (TodaState N) (TriangleCoordinates N), IsMarkovKernel κ ∧
      (∀ y, κ y = entranceLaw N y 1) ∧
      Measure.map (fun z => ((triangleCoordinatesEquiv N).symm z).swap)
        (entranceLaw (N + 1) x 1) = ν.compProd κ ∧
      (Measure.map (fun z => ((triangleCoordinatesEquiv N).symm z).2)
        (entranceLaw (N + 1) x 1)) = ν := by
  classical
  intro ν
  let ρ : TodaState N → ℝ := fun y => Real.exp (-∑ i : Fin (N + 1),
    (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψ y / r
  have hψs := (whittaker_values_ground_state N ψ hψ).1.continuous
  have hρmeas : Measurable (fun y => ENNReal.ofReal (ρ y)) := by
    have hq : Continuous (fun y : TodaState N => Real.exp (-∑ i : Fin (N + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) := by
      fun_prop
    exact ((hq.mul hψs).div_const r).measurable.ennreal_ofReal
  have hν : ν = (volume : Measure (TodaState N)).withDensity (fun y => ENNReal.ofReal (ρ y)) := rfl
  have hνprob : IsProbabilityMeasure ν := entrance_last_row_probability N x ψ hψ r hr
  let : IsProbabilityMeasure ν := hνprob
  obtain ⟨κ, hκmarkov, hκ⟩ := exists_entranceLaw_kernel N
  let : IsMarkovKernel κ := hκmarkov
  -- Compare the densities after the volume-preserving coordinate split.
  have hjoint : Measure.map (fun z => ((triangleCoordinatesEquiv N).symm z).swap)
      (entranceLaw (N + 1) x 1) = ν.compProd κ := by
    let e : TodaState N × TriangleCoordinates N ≃ᵐ TriangleCoordinates (N + 1) :=
      MeasurableEquiv.prodComm.trans (triangleCoordinatesEquiv N)
    have he : MeasurePreserving e (volume : Measure (TodaState N × TriangleCoordinates N))
        (volume : Measure (TriangleCoordinates (N + 1))) :=
      (triangleCoordinatesEquiv_measurePreserving N).comp Measure.measurePreserving_swap
    have hd : ∀ y u, ENNReal.ofReal (ρ y) *
        ((ENNReal.ofReal (ψ y))⁻¹ * entranceWeight N y 1 u) =
        (ENNReal.ofReal r)⁻¹ * entranceWeight (N + 1) x 1 (e (y, u)) := by
      intro y u
      change ENNReal.ofReal (ρ y) * ((ENNReal.ofReal (ψ y))⁻¹ * entranceWeight N y 1 u) =
        (ENNReal.ofReal r)⁻¹ * entranceWeight (N + 1) x 1 (triangleCoordinatesEquiv N (u, y))
      dsimp only [ρ, entranceWeight]
      rw [whittaker_energy_succ_split]
      simp only [neg_one_mul]
      rw [neg_add, Real.exp_add]
      have hy : ENNReal.ofReal (ψ y) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (hψ y).2.1)
      have hyt : ENNReal.ofReal (ψ y) ≠ ∞ := ENNReal.ofReal_ne_top
      rw [ENNReal.ofReal_div_of_pos hr.2.1,
        ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
        ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      rw [div_eq_mul_inv]
      calc
        _ = (ENNReal.ofReal r)⁻¹ * ENNReal.ofReal (Real.exp (-whittakerEnergy N y u)) *
            ENNReal.ofReal (Real.exp (-∑ i : Fin (N + 1),
              (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) *
            (ENNReal.ofReal (ψ y) * (ENNReal.ofReal (ψ y))⁻¹) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel hy hyt, mul_one, mul_assoc]
    apply Measure.ext_of_lintegral
    intro f hf
    rw [Measure.lintegral_compProd hf, hν,
      lintegral_withDensity_eq_lintegral_mul _ hρmeas hf.lintegral_kernel_prod_right']
    rw [entranceLaw_one_density (N + 1) x r hr]
    -- Pull the test function back, and use Tonelli on the two free blocks.
    have hmap : (fun z => ((triangleCoordinatesEquiv N).symm z).swap) = e.symm := rfl
    rw [hmap, lintegral_map_equiv]
    rw [lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun u => (ENNReal.ofReal r)⁻¹ * entranceWeight (N + 1) x 1 u) from
        measurable_const.mul (measurable_entranceWeight (N + 1) x 1))
      (show Measurable (fun z => f (e.symm z)) from hf.comp e.symm.measurable)]
    rw [he.lintegral_map_equiv _ e]
    change (∫⁻ a : TodaState N × TriangleCoordinates N,
      ((fun u => (ENNReal.ofReal r)⁻¹ * entranceWeight (N + 1) x 1 u) *
        (fun z => f (e.symm z))) (e a) ∂((volume : Measure (TodaState N)).prod
          (volume : Measure (TriangleCoordinates N)))) = _
    rw [lintegral_prod]
    · apply lintegral_congr
      intro y
      change (∫⁻ u, ((ENNReal.ofReal r)⁻¹ * entranceWeight (N + 1) x 1 (e (y, u))) *
        f (e.symm (e (y, u)))) = ENNReal.ofReal (ρ y) * ∫⁻ u, f (y, u) ∂κ y
      rw [hκ, entranceLaw_one_density N y (ψ y) (hψ y),
        lintegral_withDensity_eq_lintegral_mul _
          (show Measurable (fun u => (ENNReal.ofReal (ψ y))⁻¹ * entranceWeight N y 1 u) from
            measurable_const.mul (measurable_entranceWeight N y 1))
          (show Measurable (fun u => f (y, u)) from
            hf.comp (measurable_const.prodMk measurable_id))]
      rw [← lintegral_const_mul _ (show Measurable
        ((fun u => (ENNReal.ofReal (ψ y))⁻¹ * entranceWeight N y 1 u) *
          (fun u => f (y, u))) from (measurable_const.mul
            (measurable_entranceWeight N y 1)).mul
              (hf.comp (measurable_const.prodMk measurable_id)))]
      apply lintegral_congr
      intro u
      simp only [e.symm_apply_apply]
      rw [← hd y u]
      simp only [Pi.mul_apply]
      ring
    · exact ((measurable_const.mul (measurable_entranceWeight (N + 1) x 1)).mul
        (hf.comp e.symm.measurable)).comp e.measurable |>.aemeasurable
  refine ⟨κ, hκmarkov, hκ, hjoint, ?_⟩
  -- A Markov conditional kernel leaves the first marginal unchanged.
  have hp := congrArg (Measure.map Prod.fst) hjoint
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hp
  change Measure.map (fun z => ((triangleCoordinatesEquiv N).symm z).2)
    (entranceLaw (N + 1) x 1) = (ν.compProd κ).fst at hp
  rw [Measure.fst_compProd] at hp
  exact hp

end PathLaws.Polymer.OCY
