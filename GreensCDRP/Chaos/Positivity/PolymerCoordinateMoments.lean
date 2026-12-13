module

public import GreensCDRP.Chaos.Positivity.PolymerObjects
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Distributions.Gaussian.Real
import GreensCDRP.Chaos.Positivity.PolymerBridges
import RandomWalk.Counting
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Finite-polymer moments in Gaussian site coordinates

The finite-polymer input cited at `lem:mombd`: compute one-site Gaussian moments,
factor over visited sites, then average over bridges and identify their overlaps.
-/

@[expose] public section

open MeasureTheory RandomWalk ProbabilityTheory
open scoped BigOperators ENNReal

namespace GreensCDRP.PolymerMoments

/-! ### One standard Gaussian variable -/

private theorem gauss_exp (a : ℝ) :
    Integrable (fun y => Real.exp (a * y)) (gaussianReal 0 1) ∧
      ∫ y, Real.exp (a * y) ∂gaussianReal 0 1 = Real.exp (a ^ 2 / 2) := by
  refine ⟨integrable_exp_mul_gaussianReal a, ?_⟩
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) a
  simpa [mgf] using h

private theorem gauss_id :
    Integrable (fun y : ℝ => y) (gaussianReal 0 1) ∧ ∫ y, y ∂gaussianReal 0 1 = 0 := by
  have h := memLp_id_gaussianReal (μ := 0) (v := 1) 1
  rw [ENNReal.coe_one] at h
  exact ⟨memLp_one_iff_integrable.1 h, integral_id_gaussianReal⟩

private theorem gauss_sq :
    Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) ∧ ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 := by
  refine ⟨(memLp_id_gaussianReal 2).integrable_sq, ?_⟩
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

private theorem gauss_mul_exp (a : ℝ) :
    Integrable (fun y => y * Real.exp (a * y)) (gaussianReal 0 1) ∧
      ∫ y, y * Real.exp (a * y) ∂gaussianReal 0 1 = a * Real.exp (a ^ 2 / 2) := by
  have hint : a ∈ interior (integrableExpSet (fun y : ℝ => y) (gaussianReal 0 1)) := by simp
  refine ⟨by simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hint 1, ?_⟩
  have h1 := hasDerivAt_mgf hint
  rw [mgf_fun_id_gaussianReal] at h1
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (0 * t + (1 : NNReal) * t ^ 2 / 2))
      (a * Real.exp (a ^ 2 / 2)) a := by
    have := ((hasDerivAt_pow 2 a).div_const 2).exp
    convert this using 1
    · funext t; simp
    · simp; ring
  exact (h1.unique h2)

/-- The site factor of a bridge weight, `e^{λy - λ²/2}`.
Finite-polymer input to `lem:mombd`. -/
noncomputable def phiExp (l y : ℝ) : ℝ := Real.exp (l * y - l ^ 2 / 2)

/-- The site factor of the linear partition function, `1 + λy`.
Finite-polymer input to `lem:mombd`. -/
noncomputable def phiLin (l y : ℝ) : ℝ := 1 + l * y

private theorem phiExp_facts (l : ℝ) :
    Integrable (phiExp l) (gaussianReal 0 1) ∧ ∫ y, phiExp l y ∂gaussianReal 0 1 = 1 := by
  have h : phiExp l = fun y => Real.exp (-(l ^ 2 / 2)) * Real.exp (l * y) := by
    funext y; unfold phiExp; rw [← Real.exp_add]; ring_nf
  rw [h]
  refine ⟨(gauss_exp l).1.const_mul _, ?_⟩
  rw [integral_const_mul, (gauss_exp l).2, ← Real.exp_add]
  simp

private theorem phiExp_sq_facts (l : ℝ) :
    Integrable (fun y => phiExp l y * phiExp l y) (gaussianReal 0 1) ∧
      ∫ y, phiExp l y * phiExp l y ∂gaussianReal 0 1 = Real.exp (l ^ 2) := by
  have h : (fun y => phiExp l y * phiExp l y) =
      fun y => Real.exp (-l ^ 2) * Real.exp ((2 * l) * y) := by
    funext y; unfold phiExp; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [h]
  refine ⟨(gauss_exp (2 * l)).1.const_mul _, ?_⟩
  rw [integral_const_mul, (gauss_exp (2 * l)).2, ← Real.exp_add]
  congr 1
  ring

private theorem phiLin_facts (l : ℝ) :
    Integrable (phiLin l) (gaussianReal 0 1) ∧ ∫ y, phiLin l y ∂gaussianReal 0 1 = 1 := by
  have hc : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 1) := integrable_const _
  have hl : Integrable (fun y : ℝ => l * y) (gaussianReal 0 1) := gauss_id.1.const_mul l
  refine ⟨hc.add hl, ?_⟩
  unfold phiLin
  rw [integral_add hc hl, integral_const_mul, gauss_id.2]
  simp

private theorem phiLin_sq_facts (l : ℝ) :
    Integrable (fun y => phiLin l y * phiLin l y) (gaussianReal 0 1) ∧
      ∫ y, phiLin l y * phiLin l y ∂gaussianReal 0 1 = 1 + l ^ 2 := by
  have h : (fun y => phiLin l y * phiLin l y) = fun y => (1 + (2 * l) * y) + l ^ 2 * y ^ 2 := by
    funext y; unfold phiLin; ring
  have h0 : Integrable (fun y : ℝ => (2 * l) * y) (gaussianReal 0 1) := gauss_id.1.const_mul _
  have h1 : Integrable (fun y : ℝ => 1 + (2 * l) * y) (gaussianReal 0 1) :=
    (integrable_const _).add h0
  have h2 : Integrable (fun y : ℝ => l ^ 2 * y ^ 2) (gaussianReal 0 1) := gauss_sq.1.const_mul _
  rw [h]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_add (integrable_const _) h0, integral_const_mul,
    integral_const_mul, gauss_id.2, gauss_sq.2]
  simp

private theorem phiExp_phiLin_facts (l : ℝ) :
    Integrable (fun y => phiExp l y * phiLin l y) (gaussianReal 0 1) ∧
      ∫ y, phiExp l y * phiLin l y ∂gaussianReal 0 1 = 1 + l ^ 2 := by
  have h : (fun y => phiExp l y * phiLin l y) = fun y =>
      Real.exp (-(l ^ 2 / 2)) * Real.exp (l * y) +
        (Real.exp (-(l ^ 2 / 2)) * l) * (y * Real.exp (l * y)) := by
    funext y; unfold phiExp phiLin
    rw [show l * y - l ^ 2 / 2 = -(l ^ 2 / 2) + l * y by ring, Real.exp_add]
    ring
  have h1 := (gauss_exp l).1.const_mul (Real.exp (-(l ^ 2 / 2)))
  have h2 := (gauss_mul_exp l).1.const_mul (Real.exp (-(l ^ 2 / 2)) * l)
  rw [h]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, (gauss_exp l).2,
    (gauss_mul_exp l).2]
  have he : Real.exp (-(l ^ 2 / 2)) * Real.exp (l ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination (1 + l ^ 2) * he

/-! ### Products over the visited sites -/

/-- The coordinate measure: independent standard Gaussians indexed by the polymer sites.
Finite-polymer input to `lem:mombd`. -/
noncomputable abbrev coordGauss (n : ℕ) : Measure (↥(polymerIndices n) → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- The product of `φ` over the sites that the walk `e` visits at the times of `T`.
Finite-polymer input to `lem:mombd`. -/
noncomputable def sitePr (n : ℕ) (T : Finset ℕ) (e : Fin (polymerLength n) → Bool)
    (φ : ℝ → ℝ) (x : ↥(polymerIndices n) → ℝ) : ℝ :=
  ∏ j : ↥(polymerIndices n), if j.1.1 ∈ T ∧ walkPosition e j.1.1 = j.1.2 then φ (x j) else 1

private theorem filter_visit_eq_image {n : ℕ} {e : Fin (polymerLength n) → Bool}
    (he : e ∈ walkBridges (polymerLength n)) {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 (polymerLength n)) :
    (polymerIndices n).filter (fun j => j.1 ∈ T ∧ walkPosition e j.1 = j.2) =
      T.image (fun i => (i, walkPosition e i)) := by
  ext ⟨a, z⟩
  simp only [Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨-, ha, rfl⟩
    exact ⟨a, ha, rfl, rfl⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    have hi' := Finset.mem_Icc.1 (hT hi)
    exact ⟨mem_polymerIndices_of_mem_walkBridges he hi'.1 hi'.2, hi, rfl⟩

private theorem prod_times_eq_sitePr {n : ℕ} {e : Fin (polymerLength n) → Bool}
    (he : e ∈ walkBridges (polymerLength n)) {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 (polymerLength n)) (φ : ℝ → ℝ) (g : (ℕ × ℤ) → ℝ) :
    ∏ i ∈ T, φ (g (i, walkPosition e i)) = sitePr n T e φ (fun j => g j.1) := by
  symm
  calc sitePr n T e φ (fun j => g j.1)
      = ∏ j ∈ polymerIndices n,
          if j.1 ∈ T ∧ walkPosition e j.1 = j.2 then φ (g j) else 1 :=
        Finset.prod_coe_sort (polymerIndices n)
          (fun j => if j.1 ∈ T ∧ walkPosition e j.1 = j.2 then φ (g j) else 1)
    _ = ∏ j ∈ (polymerIndices n).filter (fun j => j.1 ∈ T ∧ walkPosition e j.1 = j.2),
          φ (g j) := (Finset.prod_filter _ _).symm
    _ = ∏ i ∈ T, φ (g (i, walkPosition e i)) := by
        rw [filter_visit_eq_image he hT, Finset.prod_image]
        intro a _ b _ h
        exact congrArg Prod.fst h

private theorem card_filter_visit_both {n : ℕ} {e f : Fin (polymerLength n) → Bool}
    (he : e ∈ walkBridges (polymerLength n)) {T₁ T₂ : Finset ℕ}
    (hT : T₁ ⊆ Finset.Icc 1 (polymerLength n)) :
    ((polymerIndices n).filter (fun j => (j.1 ∈ T₁ ∧ walkPosition e j.1 = j.2) ∧
      (j.1 ∈ T₂ ∧ walkPosition f j.1 = j.2))).card =
      ((T₁ ∩ T₂).filter (fun i => walkPosition e i = walkPosition f i)).card := by
  have hsub : (T₁ ∩ T₂).filter (fun i => walkPosition e i = walkPosition f i) ⊆
      Finset.Icc 1 (polymerLength n) :=
    (Finset.filter_subset _ _).trans (Finset.inter_subset_left.trans hT)
  have hinj : Function.Injective (fun i : ℕ => (i, walkPosition e i)) :=
    fun a b h => congrArg Prod.fst h
  rw [← Finset.card_image_of_injective _ hinj, ← filter_visit_eq_image he hsub]
  congr 1
  apply Finset.filter_congr
  intro j _
  simp only [Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
  · rintro ⟨⟨⟨h1, h3⟩, h5⟩, h2⟩
    exact ⟨⟨h1, h2⟩, h3, h5.symm.trans h2⟩

private theorem card_overlap {n : ℕ} {e f : Fin (polymerLength n) → Bool}
    (he : e ∈ walkBridges (polymerLength n)) (hf : f ∈ walkBridges (polymerLength n)) :
    ((Finset.Icc 1 (polymerLength n)).filter
      (fun i => walkPosition e i = walkPosition f i)).card = polymerOverlap n e f := by
  have hN : 1 ≤ polymerLength n := by unfold polymerLength; omega
  have hI : Finset.Icc 1 (polymerLength n) =
      insert (polymerLength n) (Finset.Icc 1 (polymerLength n - 1)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    constructor <;> intro h <;> omega
  have hEnd : walkPosition e (polymerLength n) = walkPosition f (polymerLength n) := by
    rw [(Finset.mem_filter.1 he).2, (Finset.mem_filter.1 hf).2]
  rw [hI, Finset.filter_insert, ite_eq_left hEnd, Finset.card_insert_of_notMem]
  · rfl
  · simp only [Finset.mem_filter, Finset.mem_Icc]
    omega

private theorem site_factor (φ ψ : ℝ → ℝ) (c : ℝ)
    (hφ : Integrable φ (gaussianReal 0 1) ∧ ∫ y, φ y ∂gaussianReal 0 1 = 1)
    (hψ : Integrable ψ (gaussianReal 0 1) ∧ ∫ y, ψ y ∂gaussianReal 0 1 = 1)
    (hφψ : Integrable (fun y => φ y * ψ y) (gaussianReal 0 1) ∧
      ∫ y, φ y * ψ y ∂gaussianReal 0 1 = c) (A B : Prop) [Decidable A] [Decidable B] :
    Integrable (fun y => (if A then φ y else 1) * (if B then ψ y else 1)) (gaussianReal 0 1) ∧
      ∫ y, (if A then φ y else 1) * (if B then ψ y else 1) ∂gaussianReal 0 1 =
        if A ∧ B then c else 1 := by
  by_cases hA : A
  · by_cases hB : B
    · simp only [ite_eq_left hA, ite_eq_left hB, ite_eq_left (And.intro hA hB)]
      exact hφψ
    · simp only [ite_eq_left hA, ite_eq_right hB, mul_one, ite_eq_right (fun h : A ∧ B => hB h.2)]
      exact hφ
  · by_cases hB : B
    · simp only [ite_eq_right hA, ite_eq_left hB, one_mul, ite_eq_right (fun h : A ∧ B => hA h.1)]
      exact hψ
    · simp only [ite_eq_right hA, ite_eq_right hB, mul_one, ite_eq_right (fun h : A ∧ B => hA h.1)]
      exact ⟨integrable_const _, by simp⟩

private theorem integral_sitePr {n : ℕ} (T : Finset ℕ) (e : Fin (polymerLength n) → Bool)
    {φ : ℝ → ℝ} (hφ : Integrable φ (gaussianReal 0 1) ∧ ∫ y, φ y ∂gaussianReal 0 1 = 1) :
    Integrable (sitePr n T e φ) (coordGauss n) ∧ ∫ x, sitePr n T e φ x ∂(coordGauss n) = 1 := by
  have hs : ∀ j : ↥(polymerIndices n),
      Integrable (fun y => if j.1.1 ∈ T ∧ walkPosition e j.1.1 = j.1.2 then φ y else 1)
        (gaussianReal 0 1) ∧
      ∫ y, (if j.1.1 ∈ T ∧ walkPosition e j.1.1 = j.1.2 then φ y else 1) ∂gaussianReal 0 1 =
        1 := by
    intro j
    by_cases h : j.1.1 ∈ T ∧ walkPosition e j.1.1 = j.1.2
    · simp only [ite_eq_left h]
      exact hφ
    · simp only [ite_eq_right h]
      exact ⟨integrable_const _, by simp⟩
  have hI := Integrable.fintype_prod (μ := fun _ : ↥(polymerIndices n) => gaussianReal 0 1)
    (f := fun (j : ↥(polymerIndices n)) (y : ℝ) =>
      if j.1.1 ∈ T ∧ walkPosition e j.1.1 = j.1.2 then φ y else 1) (fun j => (hs j).1)
  refine ⟨hI, ?_⟩
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (μ := fun _ : ↥(polymerIndices n) => gaussianReal 0 1)
    (fun (j : ↥(polymerIndices n)) (y : ℝ) =>
      if j.1.1 ∈ T ∧ walkPosition e j.1.1 = j.1.2 then φ y else 1)
  exact this.trans (Finset.prod_eq_one fun j _ => (hs j).2)

private theorem integral_sitePr_mul {n : ℕ} {e : Fin (polymerLength n) → Bool}
    (he : e ∈ walkBridges (polymerLength n)) (f : Fin (polymerLength n) → Bool)
    {T₁ : Finset ℕ} (T₂ : Finset ℕ) (hT : T₁ ⊆ Finset.Icc 1 (polymerLength n))
    {φ ψ : ℝ → ℝ} {c : ℝ}
    (hφ : Integrable φ (gaussianReal 0 1) ∧ ∫ y, φ y ∂gaussianReal 0 1 = 1)
    (hψ : Integrable ψ (gaussianReal 0 1) ∧ ∫ y, ψ y ∂gaussianReal 0 1 = 1)
    (hφψ : Integrable (fun y => φ y * ψ y) (gaussianReal 0 1) ∧
      ∫ y, φ y * ψ y ∂gaussianReal 0 1 = c) :
    Integrable (fun x => sitePr n T₁ e φ x * sitePr n T₂ f ψ x) (coordGauss n) ∧
      ∫ x, sitePr n T₁ e φ x * sitePr n T₂ f ψ x ∂(coordGauss n) =
        c ^ ((T₁ ∩ T₂).filter (fun i => walkPosition e i = walkPosition f i)).card := by
  have hsite := fun j : ↥(polymerIndices n) => site_factor φ ψ c hφ hψ hφψ
    (j.1.1 ∈ T₁ ∧ walkPosition e j.1.1 = j.1.2) (j.1.1 ∈ T₂ ∧ walkPosition f j.1.1 = j.1.2)
  set Φ : ↥(polymerIndices n) → ℝ → ℝ := fun j y =>
    (if j.1.1 ∈ T₁ ∧ walkPosition e j.1.1 = j.1.2 then φ y else 1) *
      (if j.1.1 ∈ T₂ ∧ walkPosition f j.1.1 = j.1.2 then ψ y else 1) with hΦ
  have hprod : (fun x => sitePr n T₁ e φ x * sitePr n T₂ f ψ x) = fun x =>
      ∏ j : ↥(polymerIndices n), Φ j (x j) := by
    funext x
    simp only [sitePr, hΦ, Finset.prod_mul_distrib]
  rw [hprod]
  refine ⟨Integrable.fintype_prod (μ := fun _ : ↥(polymerIndices n) => gaussianReal 0 1)
    (f := Φ) (fun j => (hsite j).1), ?_⟩
  refine (integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (μ := fun _ : ↥(polymerIndices n) => gaussianReal 0 1) Φ).trans ?_
  calc ∏ j : ↥(polymerIndices n), ∫ y,
        (if j.1.1 ∈ T₁ ∧ walkPosition e j.1.1 = j.1.2 then φ y else 1) *
          (if j.1.1 ∈ T₂ ∧ walkPosition f j.1.1 = j.1.2 then ψ y else 1) ∂gaussianReal 0 1
      = ∏ j : ↥(polymerIndices n),
          if (j.1.1 ∈ T₁ ∧ walkPosition e j.1.1 = j.1.2) ∧
            (j.1.1 ∈ T₂ ∧ walkPosition f j.1.1 = j.1.2) then c else 1 :=
        Finset.prod_congr rfl fun j _ => (hsite j).2
    _ = ∏ j ∈ polymerIndices n, if (j.1 ∈ T₁ ∧ walkPosition e j.1 = j.2) ∧
            (j.1 ∈ T₂ ∧ walkPosition f j.1 = j.2) then c else 1 :=
        Finset.prod_coe_sort (polymerIndices n) (fun j =>
          if (j.1 ∈ T₁ ∧ walkPosition e j.1 = j.2) ∧
            (j.1 ∈ T₂ ∧ walkPosition f j.1 = j.2) then c else 1)
    _ = ∏ j ∈ (polymerIndices n).filter (fun j => (j.1 ∈ T₁ ∧ walkPosition e j.1 = j.2) ∧
            (j.1 ∈ T₂ ∧ walkPosition f j.1 = j.2)), c := (Finset.prod_filter _ _).symm
    _ = c ^ ((T₁ ∩ T₂).filter (fun i => walkPosition e i = walkPosition f i)).card := by
        rw [Finset.prod_const, card_filter_visit_both he hT]

/-! ### The partition functions in the site coordinates -/

private theorem exp_sum_eq_prod (l : ℝ) (T : Finset ℕ) (a : ℕ → ℝ) :
    Real.exp (l * ∑ i ∈ T, a i - (T.card : ℝ) * l ^ 2 / 2) = ∏ i ∈ T, phiExp l (a i) := by
  unfold phiExp
  rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  congr 1
  ring

private theorem weight_eq {n : ℕ} (l : ℝ) (g : (ℕ × ℤ) → ℝ) (e : Fin (polymerLength n) → Bool) :
    polymerExponentialWeight n l g e =
      ∏ i ∈ Finset.Icc 1 (polymerLength n), phiExp l (g (i, walkPosition e i)) := by
  rw [← exp_sum_eq_prod, Nat.card_Icc, Nat.add_sub_cancel]
  rfl

private theorem interior_weight_eq {n : ℕ} (l : ℝ) (g : (ℕ × ℤ) → ℝ)
    (e : Fin (polymerLength n) → Bool) :
    Real.exp (l * (∑ i ∈ Finset.Icc 1 (polymerLength n - 1), g (i, walkPosition e i)) -
      ((polymerLength n : ℝ) - 1) * l ^ 2 / 2) =
      ∏ i ∈ Finset.Icc 1 (polymerLength n - 1), phiExp l (g (i, walkPosition e i)) := by
  have hN : 1 ≤ polymerLength n := by unfold polymerLength; omega
  rw [← exp_sum_eq_prod, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_sub hN, Nat.cast_one]

private theorem Icc_pred_subset (n : ℕ) :
    Finset.Icc 1 (polymerLength n - 1) ⊆ Finset.Icc 1 (polymerLength n) :=
  Finset.Icc_subset_Icc le_rfl (Nat.sub_le _ _)

/-- `R` in the site coordinates.
Finite-polymer input to `lem:mombd`. -/
noncomputable def coordR (n : ℕ) (l : ℝ) (x : ↥(polymerIndices n) → ℝ) : ℝ :=
  𝔼 e ∈ walkBridges (polymerLength n), sitePr n (Finset.Icc 1 (polymerLength n)) e (phiExp l) x

/-- `R*` in the site coordinates.
Finite-polymer input to `lem:mombd`. -/
noncomputable def coordS (n : ℕ) (l : ℝ) (x : ↥(polymerIndices n) → ℝ) : ℝ :=
  𝔼 e ∈ walkBridges (polymerLength n),
    sitePr n (Finset.Icc 1 (polymerLength n - 1)) e (phiExp l) x

/-- `Q` in the site coordinates.
Finite-polymer input to `lem:mombd`. -/
noncomputable def coordQ (n : ℕ) (l : ℝ) (x : ↥(polymerIndices n) → ℝ) : ℝ :=
  𝔼 e ∈ walkBridges (polymerLength n),
    sitePr n (Finset.Icc 1 (polymerLength n - 1)) e (phiLin l) x

/-- `H` in the site coordinates.
Finite-polymer input to `lem:mombd`. -/
noncomputable def coordH (n : ℕ) (l : ℝ) (x : ↥(polymerIndices n) → ℝ) : ℝ :=
  𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
    (polymerOverlap n e f : ℝ) *
      (sitePr n (Finset.Icc 1 (polymerLength n)) e (phiExp l) x *
        sitePr n (Finset.Icc 1 (polymerLength n)) f (phiExp l) x)

/-- The full partition function equals its coordinate formula (input to `lem:mombd`). -/
theorem polymerPartition_eq (n : ℕ) (l : ℝ) (g : (ℕ × ℤ) → ℝ) :
    polymerPartition n l g = coordR n l (fun j => g j.1) := by
  unfold polymerPartition coordR
  refine Finset.expect_congr rfl fun e he => ?_
  rw [weight_eq, prod_times_eq_sitePr he subset_rfl]

/-- The interior partition function equals its coordinate formula (input to `lem:mombd`). -/
theorem polymerInteriorPartition_eq (n : ℕ) (l : ℝ) (g : (ℕ × ℤ) → ℝ) :
    polymerInteriorPartition n l g = coordS n l (fun j => g j.1) := by
  unfold polymerInteriorPartition coordS
  refine Finset.expect_congr rfl fun e he => ?_
  rw [interior_weight_eq, prod_times_eq_sitePr he (Icc_pred_subset n)]

/-- The linear partition function equals its coordinate formula (input to `lem:mombd`). -/
theorem polymerLinearPartition_eq (n : ℕ) (l : ℝ) (g : (ℕ × ℤ) → ℝ) :
    polymerLinearPartition n l g = coordQ n l (fun j => g j.1) := by
  unfold polymerLinearPartition coordQ
  refine Finset.expect_congr rfl fun e he => ?_
  exact prod_times_eq_sitePr he (Icc_pred_subset n) (phiLin l) g

/-- The overlap partition function equals its coordinate formula (input to `lem:mombd`). -/
theorem polymerOverlapPartition_eq (n : ℕ) (l : ℝ) (g : (ℕ × ℤ) → ℝ) :
    polymerOverlapPartition n l g = coordH n l (fun j => g j.1) := by
  unfold polymerOverlapPartition coordH
  refine Finset.expect_congr rfl fun e he => Finset.expect_congr rfl fun f hf => ?_
  rw [weight_eq, weight_eq, prod_times_eq_sitePr he subset_rfl,
    prod_times_eq_sitePr hf subset_rfl, mul_assoc]

/-! ### Finite averages of integrable functions -/

/-- Finite averages preserve measurability, as used in the input to `lem:mombd`. -/
theorem measurable_finset_expect {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {F : ι → α → ℝ} (hF : ∀ i ∈ s, Measurable (F i)) :
    Measurable (fun x => 𝔼 i ∈ s, F i x) := by
  simp only [Finset.expect_eq_sum_div_card]
  exact (Finset.measurable_sum s hF).div_const _

/-- Finite averages preserve integrability, as used in the input to `lem:mombd`. -/
theorem integrable_finset_expect {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun x => 𝔼 i ∈ s, F i x) μ := by
  simp only [Finset.expect_eq_sum_div_card]
  exact (integrable_finsetSum s hF).div_const _

/-- Integration commutes with finite averages, as used in the input to `lem:mombd`. -/
theorem integral_finset_expect {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    ∫ x, 𝔼 i ∈ s, F i x ∂μ = 𝔼 i ∈ s, ∫ x, F i x ∂μ := by
  simp only [Finset.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum s hF]

/-! ### The moment identities in the site coordinates -/

private theorem moment_pair {n : ℕ} {T₁ : Finset ℕ} (T₂ : Finset ℕ)
    (hT : T₁ ⊆ Finset.Icc 1 (polymerLength n)) {φ ψ : ℝ → ℝ} {c : ℝ}
    (hφ : Integrable φ (gaussianReal 0 1) ∧ ∫ y, φ y ∂gaussianReal 0 1 = 1)
    (hψ : Integrable ψ (gaussianReal 0 1) ∧ ∫ y, ψ y ∂gaussianReal 0 1 = 1)
    (hφψ : Integrable (fun y => φ y * ψ y) (gaussianReal 0 1) ∧
      ∫ y, φ y * ψ y ∂gaussianReal 0 1 = c)
    (a : (Fin (polymerLength n) → Bool) → (Fin (polymerLength n) → Bool) → ℝ) :
    Integrable (fun x => 𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
        a e f * (sitePr n T₁ e φ x * sitePr n T₂ f ψ x)) (coordGauss n) ∧
      ∫ x, (𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
        a e f * (sitePr n T₁ e φ x * sitePr n T₂ f ψ x)) ∂(coordGauss n) =
      𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
        a e f * c ^ ((T₁ ∩ T₂).filter (fun i => walkPosition e i = walkPosition f i)).card := by
  have hp := fun e (he : e ∈ walkBridges (polymerLength n)) f =>
    integral_sitePr_mul he f T₂ hT hφ hψ hφψ
  have hi : ∀ e ∈ walkBridges (polymerLength n), ∀ f ∈ walkBridges (polymerLength n),
      Integrable (fun x => a e f * (sitePr n T₁ e φ x * sitePr n T₂ f ψ x)) (coordGauss n) :=
    fun e he f _ => (hp e he f).1.const_mul _
  have hi' : ∀ e ∈ walkBridges (polymerLength n), Integrable (fun x =>
      𝔼 f ∈ walkBridges (polymerLength n), a e f * (sitePr n T₁ e φ x * sitePr n T₂ f ψ x))
      (coordGauss n) :=
    fun e he => integrable_finset_expect _ (hi e he)
  refine ⟨integrable_finset_expect _ hi', ?_⟩
  rw [integral_finset_expect _ hi']
  refine Finset.expect_congr rfl fun e he => ?_
  rw [integral_finset_expect _ (hi e he)]
  refine Finset.expect_congr rfl fun f _ => ?_
  rw [integral_const_mul, (hp e he f).2]

/-- The finite-polymer bridge average is nonempty (input to `lem:mombd`). -/
theorem bridges_nonempty (n : ℕ) : (walkBridges (polymerLength n)).Nonempty :=
  walkBridges_nonempty (even_polymerLength n)

/-- The full coordinate partition function has mean one (input to `lem:mombd`). -/
theorem coord_R (n : ℕ) (l : ℝ) :
    Integrable (coordR n l) (coordGauss n) ∧ ∫ x, coordR n l x ∂(coordGauss n) = 1 := by
  have hs := fun e => integral_sitePr (n := n) (Finset.Icc 1 (polymerLength n)) e
    (phiExp_facts l)
  refine ⟨integrable_finset_expect _ fun e _ => (hs e).1, ?_⟩
  unfold coordR
  rw [integral_finset_expect _ fun e _ => (hs e).1]
  exact (Finset.expect_congr rfl fun e _ => (hs e).2).trans
    (Finset.expect_const (bridges_nonempty n) 1)

/-- The full second moment is the exponential overlap average (input to `lem:mombd`). -/
theorem coord_R_sq (n : ℕ) (l : ℝ) :
    Integrable (fun x => coordR n l x ^ 2) (coordGauss n) ∧
      ∫ x, coordR n l x ^ 2 ∂(coordGauss n) =
        𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
          Real.exp (l ^ 2 * (polymerOverlap n e f : ℝ)) := by
  have hF : (fun x => coordR n l x ^ 2) = fun x =>
      𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
        (fun _ _ => (1 : ℝ)) e f *
          (sitePr n (Finset.Icc 1 (polymerLength n)) e (phiExp l) x *
            sitePr n (Finset.Icc 1 (polymerLength n)) f (phiExp l) x) := by
    funext x
    simp only [coordR, sq, Finset.expect_mul_expect, one_mul]
  obtain ⟨hi, hv⟩ := moment_pair (Finset.Icc 1 (polymerLength n)) subset_rfl
    (phiExp_facts l) (phiExp_facts l) (phiExp_sq_facts l) (fun _ _ => (1 : ℝ))
  rw [hF]
  refine ⟨hi, hv.trans ?_⟩
  refine Finset.expect_congr rfl fun e he => Finset.expect_congr rfl fun f hf => ?_
  rw [Finset.inter_self, card_overlap he hf, one_mul, ← Real.exp_nat_mul, mul_comm]

/-- The overlap mean is the overlap-weighted exponential average (input to `lem:mombd`). -/
theorem coord_H (n : ℕ) (l : ℝ) :
    Integrable (coordH n l) (coordGauss n) ∧
      ∫ x, coordH n l x ∂(coordGauss n) =
        𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
          (polymerOverlap n e f : ℝ) * Real.exp (l ^ 2 * (polymerOverlap n e f : ℝ)) := by
  obtain ⟨hi, hv⟩ := moment_pair (Finset.Icc 1 (polymerLength n)) subset_rfl
    (phiExp_facts l) (phiExp_facts l) (phiExp_sq_facts l)
    (fun e f => (polymerOverlap n e f : ℝ))
  refine ⟨hi, ?_⟩
  unfold coordH
  refine hv.trans ?_
  refine Finset.expect_congr rfl fun e he => Finset.expect_congr rfl fun f hf => ?_
  rw [Finset.inter_self, card_overlap he hf, ← Real.exp_nat_mul, mul_comm (polymerOverlap n e f : ℝ) (l ^ 2)]

/-- The interior second moment is the interior-overlap average (input to `lem:mombd`). -/
theorem coord_S_sq (n : ℕ) (l : ℝ) :
    Integrable (fun x => coordS n l x ^ 2) (coordGauss n) ∧
      ∫ x, coordS n l x ^ 2 ∂(coordGauss n) =
        𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
          Real.exp (l ^ 2 * (polymerInteriorOverlap n e f : ℝ)) := by
  have hF : (fun x => coordS n l x ^ 2) = fun x =>
      𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
        (fun _ _ => (1 : ℝ)) e f *
          (sitePr n (Finset.Icc 1 (polymerLength n - 1)) e (phiExp l) x *
            sitePr n (Finset.Icc 1 (polymerLength n - 1)) f (phiExp l) x) := by
    funext x
    simp only [coordS, sq, Finset.expect_mul_expect, one_mul]
  obtain ⟨hi, hv⟩ := moment_pair (Finset.Icc 1 (polymerLength n - 1)) (Icc_pred_subset n)
    (phiExp_facts l) (phiExp_facts l) (phiExp_sq_facts l) (fun _ _ => (1 : ℝ))
  rw [hF]
  refine ⟨hi, hv.trans ?_⟩
  refine Finset.expect_congr rfl fun e _ => Finset.expect_congr rfl fun f _ => ?_
  rw [Finset.inter_self, one_mul, ← Real.exp_nat_mul, mul_comm]
  rfl

/-- The linear second moment is the polynomial overlap average (input to `lem:mombd`). -/
theorem coord_Q_sq (n : ℕ) (l : ℝ) :
    Integrable (fun x => coordQ n l x ^ 2) (coordGauss n) ∧
      ∫ x, coordQ n l x ^ 2 ∂(coordGauss n) =
        𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
          (1 + l ^ 2) ^ polymerInteriorOverlap n e f := by
  have hF : (fun x => coordQ n l x ^ 2) = fun x =>
      𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
        (fun _ _ => (1 : ℝ)) e f *
          (sitePr n (Finset.Icc 1 (polymerLength n - 1)) e (phiLin l) x *
            sitePr n (Finset.Icc 1 (polymerLength n - 1)) f (phiLin l) x) := by
    funext x
    simp only [coordQ, sq, Finset.expect_mul_expect, one_mul]
  obtain ⟨hi, hv⟩ := moment_pair (Finset.Icc 1 (polymerLength n - 1)) (Icc_pred_subset n)
    (phiLin_facts l) (phiLin_facts l) (phiLin_sq_facts l) (fun _ _ => (1 : ℝ))
  rw [hF]
  refine ⟨hi, hv.trans ?_⟩
  refine Finset.expect_congr rfl fun e _ => Finset.expect_congr rfl fun f _ => ?_
  rw [Finset.inter_self, one_mul]
  rfl

/-- The interior-linear mixed moment is the polynomial overlap average (input to `lem:mombd`). -/
theorem coord_SQ (n : ℕ) (l : ℝ) :
    Integrable (fun x => coordS n l x * coordQ n l x) (coordGauss n) ∧
      ∫ x, coordS n l x * coordQ n l x ∂(coordGauss n) =
        𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
          (1 + l ^ 2) ^ polymerInteriorOverlap n e f := by
  have hF : (fun x => coordS n l x * coordQ n l x) = fun x =>
      𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
        (fun _ _ => (1 : ℝ)) e f *
          (sitePr n (Finset.Icc 1 (polymerLength n - 1)) e (phiExp l) x *
            sitePr n (Finset.Icc 1 (polymerLength n - 1)) f (phiLin l) x) := by
    funext x
    simp only [coordS, coordQ, Finset.expect_mul_expect, one_mul]
  obtain ⟨hi, hv⟩ := moment_pair (Finset.Icc 1 (polymerLength n - 1)) (Icc_pred_subset n)
    (phiExp_facts l) (phiLin_facts l) (phiExp_phiLin_facts l) (fun _ _ => (1 : ℝ))
  rw [hF]
  refine ⟨hi, hv.trans ?_⟩
  refine Finset.expect_congr rfl fun e _ => Finset.expect_congr rfl fun f _ => ?_
  rw [Finset.inter_self, one_mul]
  rfl

/-- The full-interior mixed moment is the interior-overlap average (input to `lem:mombd`). -/
theorem coord_RS (n : ℕ) (l : ℝ) :
    Integrable (fun x => coordR n l x * coordS n l x) (coordGauss n) ∧
      ∫ x, coordR n l x * coordS n l x ∂(coordGauss n) =
        𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
          Real.exp (l ^ 2 * (polymerInteriorOverlap n e f : ℝ)) := by
  have hF : (fun x => coordR n l x * coordS n l x) = fun x =>
      𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
        (fun _ _ => (1 : ℝ)) e f *
          (sitePr n (Finset.Icc 1 (polymerLength n)) e (phiExp l) x *
            sitePr n (Finset.Icc 1 (polymerLength n - 1)) f (phiExp l) x) := by
    funext x
    simp only [coordR, coordS, Finset.expect_mul_expect, one_mul]
  obtain ⟨hi, hv⟩ := moment_pair (Finset.Icc 1 (polymerLength n - 1)) subset_rfl
    (phiExp_facts l) (phiExp_facts l) (phiExp_sq_facts l) (fun _ _ => (1 : ℝ))
  rw [hF]
  refine ⟨hi, hv.trans ?_⟩
  refine Finset.expect_congr rfl fun e _ => Finset.expect_congr rfl fun f _ => ?_
  rw [Finset.inter_eq_right.2 (Icc_pred_subset n), one_mul, ← Real.exp_nat_mul, mul_comm]
  rfl

end GreensCDRP.PolymerMoments
