module

public import KPZHorizon.Zhang.BurkeGaussStein
public import KPZHorizon.Zhang.BurkeGammaStein
public import KPZHorizon.Zhang.BurkeProductLawAux

@[expose] public section

/-!
# One-corner product law

Z, `rem:Stein-operators` and `eq:one-corner-product-law`.
The accepted weighted scalar characterizations give the product law at terminal level one.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped ENNReal NNReal

namespace KPZHorizon.Zhang

/-- Bounded Borel product tests factor at one corner; Z, `eq:one-corner-product-law`. -/
theorem corner_product_law_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0)
    (hst : ∀ r, s r < t r) (a : Fin (m + 1) → ℝ)
    (ha : StrictMono a) (ha0 : a 0 = c)
    (h : (Fin p → ℝ) → ℝ) (hh : Measurable h) (hhb : ∃ C : ℝ, ∀ z, |h z| ≤ C)
    (f : Fin m → ℝ → ℝ) (hf : ∀ j, Measurable (f j))
    (hfb : ∀ j, ∃ C : ℝ, ∀ z, |f j z| ≤ C)
    (ψ : ℝ → ℝ) (hψ : Measurable ψ) (hψb : ∃ C : ℝ, ∀ z, |ψ z| ≤ C) :
    Integrable (fun M => h (upperVariables M c s t)) P ∧
    Integrable (fun M => ψ (G M 0 c)) P ∧
    (∀ j, Integrable (fun M => f j (lowerVariables M a j)) P) ∧
    Integrable (fun M => h (upperVariables M c s t) * ψ (G M 0 c) *
      ∏ j, f j (lowerVariables M a j)) P ∧
    (∫ M, h (upperVariables M c s t) * ψ (G M 0 c) *
      ∏ j, f j (lowerVariables M a j) ∂P) =
      (∫ M, h (upperVariables M c s t) ∂P) * (∫ M, ψ (G M 0 c) ∂P) *
        ∏ j, ∫ M, f j (lowerVariables M a j) ∂P := by
  -- Every coordinate of the finite corner vector is measurable.
  have hU := measurable_upperVariables (β := β) (φ := φ.toFun) c s t
  have hG := measurable_partitionRatio (β := β) (φ := φ) 0 c
  have hX := measurable_lowerVariables (β := β) (φ := φ) a
  have hUG := hU.prodMk hG
  have hUX := hU.prodMk hX
  -- Gaussian characterization makes each lower increment independent of its complement.
  have hcoord (j : Fin m) :
      IndepFun (fun M => ((upperVariables M c s t, G M 0 c),
        fun i : {i : Fin m // i ≠ j} => lowerVariables M a i.val))
        (fun M => lowerVariables M a j) P := by
    have hcomp := hUG.prodMk (Measurable.of_eval fun i : {i : Fin m // i ≠ j} =>
      (measurable_pi_apply i.val).comp hX)
    exact (CornerProduct.law_and_indep_of_weighted P _ _ hcomp
      ((measurable_pi_apply j).comp hX) _
      (corner_weighted_gaussian_provider P hB hind c s t hst a ha ha0 j)).2
  -- Gamma characterization separates the vertical variable from the upper vector.
  have hvertical := CornerProduct.law_and_indep_of_weighted P _ _ hUX hG _
    (corner_weighted_gamma_provider P hB hind c s t hst a ha ha0)
  have hUGind : IndepFun (fun M => upperVariables M c s t) (fun M => G M 0 c) P :=
    hvertical.2.comp measurable_fst measurable_id
  -- All bounded Borel factors, and their finite product, are integrable.
  have hiU := CornerProduct.integrable_bounded P _ (hh.comp hU)
    (by obtain ⟨C, hC⟩ := hhb; exact ⟨C, fun M => hC _⟩)
  have hiG := CornerProduct.integrable_bounded P _ (hψ.comp hG)
    (by obtain ⟨C, hC⟩ := hψb; exact ⟨C, fun M => hC _⟩)
  have hiX (j : Fin m) := CornerProduct.integrable_bounded P _
    ((hf j).comp ((measurable_pi_apply j).comp hX))
    (by obtain ⟨C, hC⟩ := hfb j; exact ⟨C, fun M => hC _⟩)
  have hbUG : ∃ C : ℝ, ∀ M : Model β φ.toFun,
      |h (upperVariables M c s t) * ψ (G M 0 c)| ≤ C :=
    CornerProduct.bounded_mul _ _
      (by obtain ⟨C, hC⟩ := hhb; exact ⟨C, fun M => hC _⟩)
      (by obtain ⟨C, hC⟩ := hψb; exact ⟨C, fun M => hC _⟩)
  have hbX := CornerProduct.bounded_prod Finset.univ
    (fun j (M : Model β φ.toFun) => f j (lowerVariables M a j))
    (fun j => by obtain ⟨C, hC⟩ := hfb j; exact ⟨C, fun M => hC _⟩)
  have hi := CornerProduct.integrable_bounded P _
    (((hh.comp hU).mul (hψ.comp hG)).mul
      (Finset.measurable_prod Finset.univ fun j _ =>
        (hf j).comp ((measurable_pi_apply j).comp hX)))
    (CornerProduct.bounded_mul _ _ hbUG hbX)
  refine ⟨hiU, hiG, hiX, hi, ?_⟩
  -- Remove the lower factors one at a time, retaining the same corner and mesh.
  have hiUG := CornerProduct.integrable_bounded P _ ((hh.comp hU).mul (hψ.comp hG)) hbUG
  have hprod := (CornerProduct.integral_product_complements P _ _ hUG hX hcoord
    (fun z => h z.1 * ψ z.2) ((hh.comp measurable_fst).mul (hψ.comp measurable_snd))
    f hf Finset.univ hiUG hiX).2
  change (∫ M, h (upperVariables M c s t) * ψ (G M 0 c) *
      ∏ j, f j (lowerVariables M a j) ∂P) =
    (∫ M, h (upperVariables M c s t) * ψ (G M 0 c) ∂P) *
      ∏ j, ∫ M, f j (lowerVariables M a j) ∂P at hprod
  rw [hprod]
  -- The remaining two factors separate by the Gamma weighted law.
  rw [hUGind.integral_fun_comp_mul_comp hU.aemeasurable hG.aemeasurable
    hh.aestronglyMeasurable hψ.aestronglyMeasurable]

/-- Finite corner meshes have the Gaussian and Gamma marginal laws and independence; Z, `cor:Burke`. -/
theorem CornerProduct.corner_mesh_laws {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0) (hst : ∀ r, s r < t r)
    (a : Fin (m + 1) → ℝ) (ha : StrictMono a) (ha0 : a 0 = c) :
    (∀ j : Fin m, HasLaw (fun M => lowerVariables M a j)
      (gaussianReal 0 ⟨a j.succ - a j.castSucc,
        (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩) P) ∧
    iIndepFun (fun j M => lowerVariables M a j) P ∧
    IndepFun (fun M => (upperVariables M c s t, G M 0 c))
      (fun M => lowerVariables M a) P ∧
    HasLaw (fun M => G M 0 c) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P ∧
    IndepFun (fun M => (upperVariables M c s t, lowerVariables M a))
      (fun M => G M 0 c) P := by
  have hU := measurable_upperVariables (β := β) (φ := φ.toFun) c s t
  have hG := measurable_partitionRatio (β := β) (φ := φ) 0 c
  have hX := measurable_lowerVariables (β := β) (φ := φ) a
  -- Each scalar characterization includes its marginal and complement independence.
  have hcoord (j : Fin m) := CornerProduct.law_and_indep_of_weighted P _ _
    ((hU.prodMk hG).prodMk (Measurable.of_eval fun i : {i : Fin m // i ≠ j} =>
      (measurable_pi_apply i.val).comp hX))
    ((measurable_pi_apply j).comp hX) _
    (corner_weighted_gaussian_provider P hB hind c s t hst a ha ha0 j)
  have hvertical := CornerProduct.law_and_indep_of_weighted P _ _ (hU.prodMk hX) hG _
    (corner_weighted_gamma_provider P hB hind c s t hst a ha ha0)
  -- Rectangle induction and product tests identify the joint finite vector.
  exact ⟨fun j => (hcoord j).1,
    CornerProduct.iIndep_of_complements P _ _ (fun j => (hcoord j).2),
    CornerProduct.indep_vector_of_complements P _ _ (hU.prodMk hG) hX
      (fun j => (hcoord j).2), hvertical⟩

end KPZHorizon.Zhang
