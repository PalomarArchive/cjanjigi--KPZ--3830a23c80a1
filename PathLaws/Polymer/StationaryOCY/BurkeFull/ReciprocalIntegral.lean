module

public import PathLaws.Polymer.StationaryOCY.BurkeFull.OneLevelConsequences

@[expose] public section

/-!
# The one-level reciprocal integral

Z, `eq:Z`, `eq:vertical`, and `eq:gamma-law`. The integral formula is
pathwise on the approved model domain, with its integrability and positivity.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

/-- The reciprocal formula includes its finite positive integral domain;
Z, `eq:Z` and `eq:vertical`, at one level. -/
private theorem one_level_reciprocal_integral {β : PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) (c : ℝ) :
    IntegrableOn (fun γ => Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
      StationaryOneLevel.originalPath M 1 c - γ))) (Ioi 0) ∧
    0 < (∫ γ in Ioi 0, Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
      StationaryOneLevel.originalPath M 1 c - γ))) ∧
    StationaryOneLevel.G M 0 c = (∫ γ in Ioi 0,
      Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
        StationaryOneLevel.originalPath M 1 c - γ)))⁻¹ := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let w := StationaryOneLevel.weight β (StationaryOneLevel.environment M 0) c 0
    StationaryOneLevel.fullCutoff (StationaryOneLevel.zeroTilt β)
  let E : ℝ → ℝ := fun γ =>
    Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ - γ))
  have henv : StationaryOneLevel.environment M 0 = M.val := dite_eq_left rfl
  have hw (γ : ℝ) : w γ = Real.exp (β.val * StationaryOneLevel.hamiltonian M.val c 0 γ) := by
    simp only [w, StationaryOneLevel.weight, henv, StationaryOneLevel.zeroTilt,
      zero_mul, zero_add, StationaryOneLevel.fullCutoff, ENNReal.ofReal_lt_top,
      ↓reduceIte, mul_one]
  have hd : Measurable (fun γ : ℝ => ENNReal.ofReal (β.val * Real.exp (-β.val * γ))) :=
    (by fun_prop : Measurable (fun γ : ℝ => β.val * Real.exp (-β.val * γ))).ennreal_ofReal
  have hdn (γ : ℝ) : 0 ≤ β.val * Real.exp (-β.val * γ) :=
    mul_nonneg β.property.le (Real.exp_nonneg _)
  have hproduct (γ : ℝ) : β.val * Real.exp (-β.val * γ) * w γ = β.val * E γ := by
    rw [hw]
    change β.val * Real.exp (-β.val * γ) *
      Real.exp (β.val * StationaryOneLevel.hamiltonian M.val c 0 γ) =
      β.val * Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ - γ))
    rw [mul_assoc, ← Real.exp_add]
    apply congrArg (fun z => β.val * Real.exp z)
    ring
  -- Remove the reference density and cancel the printed beta normalization.
  obtain ⟨hi, hp⟩ := StationaryOneLevel.partition_pos_provider M 0 c 0
    StationaryOneLevel.fullCutoff (StationaryOneLevel.zeroTilt β)
  change Integrable w (StationaryOneLevel.reference β 0) at hi
  simp only [StationaryOneLevel.reference, ↓reduceIte] at hi
  rw [integrable_withDensity_iff_integrable_smul' hd (by simp)] at hi
  simp only [ENNReal.toReal_ofReal (hdn _), smul_eq_mul] at hi
  have hβE : Integrable (fun γ => β.val * E γ) μ :=
    hi.congr (Filter.Eventually.of_forall hproduct)
  have hE : Integrable E μ := by
    convert hβE.const_mul β.val⁻¹ using 1
    ext γ
    rw [← mul_assoc, inv_mul_cancel₀ β.property.ne', one_mul]
  have hZ : StationaryOneLevel.Z M 0 c 0 = ∫ γ, E γ ∂μ := by
    change StationaryOneLevel.normalization β 0 *
      ∫ γ, w γ ∂StationaryOneLevel.reference β 0 = _
    simp only [StationaryOneLevel.reference, ↓reduceIte]
    rw [integral_withDensity_eq_integral_toReal_smul hd (by simp)]
    simp only [ENNReal.toReal_ofReal (hdn _), smul_eq_mul, hproduct,
      integral_const_mul, StationaryOneLevel.normalization, Fin.val_zero,
      Nat.sub_zero, pow_one]
    exact inv_mul_cancel_left₀ β.property.ne' _
  have hZE : 0 < ∫ γ, E γ ∂μ := hZ ▸ hp
  -- Subtract the terminal path inside the exponential before taking the ratio.
  let a := Real.exp (-(β.val * StationaryOneLevel.originalPath M 1 c))
  have ha : 0 < a := Real.exp_pos _
  have hfactor (γ : ℝ) :
      Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
        StationaryOneLevel.originalPath M 1 c - γ)) = a * E γ := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hI : (∫ γ in Ioi 0,
      Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
        StationaryOneLevel.originalPath M 1 c - γ))) =
      a * StationaryOneLevel.Z M 0 c 0 := by
    simp only [hfactor, integral_const_mul, hZ]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa only [IntegrableOn, hfactor] using hE.const_mul a
  · rw [hI, hZ]
    exact mul_pos ha hZE
  · rw [StationaryOneLevel.G, (StationaryOneLevel.terminal_level_provider M 0 c).1,
      henv, hI, mul_inv_rev]
    change Real.exp (β.val * M.val 1 c) / StationaryOneLevel.Z M 0 c 0 =
      (StationaryOneLevel.Z M 0 c 0)⁻¹ * a⁻¹
    rw [div_eq_mul_inv, mul_comm]
    congr 1
    change Real.exp (β.val * M.val 1 c) = (Real.exp (-(β.val * M.val 1 c)))⁻¹
    rw [Real.exp_neg, inv_inv]

/-- The one-level ratio has the Gamma law and the guarded reciprocal-integral
formula; Z, `eq:gamma-law`, `eq:Z`, and `eq:vertical`. -/
theorem gamma_law_zhang_of_full_of_deps
    (hfull : ∀ (n : ℕ+) (β : PositiveReal)
      (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
      (_ : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
      (_ : iIndepFun (fun i => fun M : Model β n.val => M.val i) P)
      (x : DownRightPath n),
      iIndepFun (pathOutput x) P ∧
        (∀ k, is_standard_brownian_on (horizontalInterval x k)
          (fun s M => horizontal M x k s) P) ∧
        (∀ i, HasLaw (fun M => G M (x.val i) i)
          (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P) ∧
        (∀ᵐ M ∂P, ∀ k, Continuous (horizontal M x k)))
    {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (StationaryOneLevel.Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) P)
    (hind : IndepFun (fun M => StationaryOneLevel.originalPath M 0)
      (fun M => StationaryOneLevel.originalPath M 1) P) (c : ℝ) :
    HasLaw (fun M => StationaryOneLevel.G M 0 c) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P ∧
      (∀ᵐ M ∂P,
        IntegrableOn (fun γ => Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
          StationaryOneLevel.originalPath M 1 c - γ))) (Ioi 0) ∧
        0 < (∫ γ in Ioi 0, Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
          StationaryOneLevel.originalPath M 1 c - γ))) ∧
        StationaryOneLevel.G M 0 c = (∫ γ in Ioi 0,
          Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
            StationaryOneLevel.originalPath M 1 c - γ)))⁻¹) := by
  -- The law is the one-level specialization of full Burke.
  have hlaw := (burke_one_level_of_full_of_deps hfull P hB hind c).2.2.1
  -- The integral identity holds for every model on its actual domain.
  have hformula := Filter.Eventually.of_forall (f := ae P) fun M : StationaryOneLevel.Model β φ =>
    one_level_reciprocal_integral M c
  exact ⟨hlaw, hformula⟩

end PathLaws.StationaryOCY
