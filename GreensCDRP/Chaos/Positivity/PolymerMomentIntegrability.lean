module

public import GreensCDRP.Chaos.Positivity.PolymerCoordinateMoments
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Algebra.MvPolynomial.Eval
import GreensCDRP.Chaos.Positivity.PolymerCells
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-!
# Gaussian integrability of finite-polymer observables

For the finite-polymer input to `lem:mombd`, exponential growth is stable under
sums, products and nonnegative powers. Gaussian exponential moments give integrability;
the white-noise coordinate law transfers it to the actual environment.
-/

@[expose] public section

open MeasureTheory RandomWalk ProbabilityTheory
open scoped BigOperators ENNReal

namespace GreensCDRP.PolymerMoments

/-! ### Exponential growth and integrability -/

/-- `|F x| ≤ C e^{B ∑ |x_j|}` for some `C, B ≥ 0`.
Finite-polymer input to `lem:mombd`. -/
def ExpGrowth {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ) : Prop :=
  ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ x, |F x| ≤ C * Real.exp (B * ∑ j, |x j|)

section Growth

variable {ι : Type*} [Fintype ι]

private theorem ExpGrowth.congr {F G : (ι → ℝ) → ℝ} (hF : ExpGrowth F) (h : ∀ x, G x = F x) :
    ExpGrowth G := by
  obtain ⟨C, B, hC, hB, hb⟩ := hF
  exact ⟨C, B, hC, hB, fun x => (h x).symm ▸ hb x⟩

private theorem sum_abs_nonneg (x : ι → ℝ) : 0 ≤ ∑ j, |x j| :=
  Finset.sum_nonneg fun j _ => abs_nonneg (x j)

private theorem expGrowth_const (a : ℝ) : ExpGrowth (fun _ : ι → ℝ => a) :=
  ⟨|a|, 0, abs_nonneg a, le_rfl, fun x => by simp⟩

private theorem expGrowth_coord (j : ι) : ExpGrowth (fun x : ι → ℝ => x j) := by
  refine ⟨1, 1, zero_le_one, zero_le_one, fun x => ?_⟩
  have h1 : |x j| ≤ ∑ k, |x k| :=
    Finset.single_le_sum (f := fun k => |x k|) (fun k _ => abs_nonneg (x k))
      (Finset.mem_univ j)
  have h2 := Real.add_one_le_exp (∑ k, |x k|)
  rw [one_mul, one_mul]
  linarith

private theorem ExpGrowth.add {F G : (ι → ℝ) → ℝ} (hF : ExpGrowth F) (hG : ExpGrowth G) :
    ExpGrowth (fun x => F x + G x) := by
  obtain ⟨C₁, B₁, hC₁, hB₁, h₁⟩ := hF
  obtain ⟨C₂, B₂, hC₂, hB₂, h₂⟩ := hG
  refine ⟨C₁ + C₂, max B₁ B₂, add_nonneg hC₁ hC₂, le_max_of_le_left hB₁, fun x => ?_⟩
  have hs := sum_abs_nonneg x
  have e₁ : Real.exp (B₁ * ∑ j, |x j|) ≤ Real.exp (max B₁ B₂ * ∑ j, |x j|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
  have e₂ : Real.exp (B₂ * ∑ j, |x j|) ≤ Real.exp (max B₁ B₂ * ∑ j, |x j|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)
  calc |F x + G x| ≤ |F x| + |G x| := abs_add_le _ _
    _ ≤ C₁ * Real.exp (B₁ * ∑ j, |x j|) + C₂ * Real.exp (B₂ * ∑ j, |x j|) :=
        add_le_add (h₁ x) (h₂ x)
    _ ≤ C₁ * Real.exp (max B₁ B₂ * ∑ j, |x j|) + C₂ * Real.exp (max B₁ B₂ * ∑ j, |x j|) :=
        add_le_add (mul_le_mul_of_nonneg_left e₁ hC₁) (mul_le_mul_of_nonneg_left e₂ hC₂)
    _ = (C₁ + C₂) * Real.exp (max B₁ B₂ * ∑ j, |x j|) := by ring

/-- Products preserve exponential growth (finite-polymer input to `lem:mombd`). -/
theorem ExpGrowth.mul {F G : (ι → ℝ) → ℝ} (hF : ExpGrowth F) (hG : ExpGrowth G) :
    ExpGrowth (fun x => F x * G x) := by
  obtain ⟨C₁, B₁, hC₁, hB₁, h₁⟩ := hF
  obtain ⟨C₂, B₂, hC₂, hB₂, h₂⟩ := hG
  refine ⟨C₁ * C₂, B₁ + B₂, mul_nonneg hC₁ hC₂, add_nonneg hB₁ hB₂, fun x => ?_⟩
  calc |F x * G x| = |F x| * |G x| := abs_mul _ _
    _ ≤ (C₁ * Real.exp (B₁ * ∑ j, |x j|)) * (C₂ * Real.exp (B₂ * ∑ j, |x j|)) :=
        mul_le_mul (h₁ x) (h₂ x) (abs_nonneg _) (mul_nonneg hC₁ (Real.exp_pos _).le)
    _ = C₁ * C₂ * Real.exp ((B₁ + B₂) * ∑ j, |x j|) := by
        rw [add_mul, Real.exp_add]; ring

/-- Nonnegative powers preserve exponential growth (finite-polymer input to `lem:mombd`). -/
theorem ExpGrowth.rpow {F : (ι → ℝ) → ℝ} (hF : ExpGrowth F) {p : ℝ} (hp : 0 ≤ p) :
    ExpGrowth (fun x => |F x| ^ p) := by
  obtain ⟨C, B, hC, hB, h⟩ := hF
  refine ⟨C ^ p, B * p, Real.rpow_nonneg hC p, mul_nonneg hB hp, fun x => ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  calc |F x| ^ p ≤ (C * Real.exp (B * ∑ j, |x j|)) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (h x) hp
    _ = C ^ p * Real.exp (B * p * ∑ j, |x j|) := by
        rw [Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2
        ring

private theorem expGrowth_sum {κ : Type*} (s : Finset κ) {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ i ∈ s, ExpGrowth (F i)) : ExpGrowth (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (expGrowth_const 0).congr fun x => Finset.sum_empty
  | insert a s ha ih =>
    refine ((hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))).congr fun x => ?_
    exact Finset.sum_insert ha

private theorem expGrowth_prod {κ : Type*} (s : Finset κ) {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ i ∈ s, ExpGrowth (F i)) : ExpGrowth (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (expGrowth_const 1).congr fun x => Finset.prod_empty
  | insert a s ha ih =>
    refine ((hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))).congr fun x => ?_
    exact Finset.prod_insert ha

private theorem expGrowth_expect {κ : Type*} (s : Finset κ) {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ i ∈ s, ExpGrowth (F i)) : ExpGrowth (fun x => 𝔼 i ∈ s, F i x) :=
  ((expGrowth_sum s hF).mul (expGrowth_const ((s.card : ℝ)⁻¹))).congr fun x => by
    rw [Finset.expect_eq_sum_div_card, div_eq_mul_inv]

private theorem expGrowth_exp {F : (ι → ℝ) → ℝ} (A B : ℝ) (hB : 0 ≤ B)
    (h : ∀ x, F x ≤ A + B * ∑ j, |x j|) : ExpGrowth (fun x => Real.exp (F x)) := by
  refine ⟨Real.exp A, B, (Real.exp_pos A).le, hB, fun x => ?_⟩
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.2 (h x)

private theorem expGrowth_ite (A : Prop) [Decidable A] {F : (ι → ℝ) → ℝ} (hF : ExpGrowth F) :
    ExpGrowth (fun x => if A then F x else 1) := by
  by_cases h : A
  · exact hF.congr fun x => ite_eq_left h
  · exact (expGrowth_const 1).congr fun x => ite_eq_right h

private theorem expGrowth_eval (p : MvPolynomial ι ℝ) :
    ExpGrowth (fun x => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact (expGrowth_const a).congr fun x => MvPolynomial.eval_C a
  | add p q hp hq => exact (hp.add hq).congr fun x => map_add _ p q
  | mul_X p j hp =>
    exact (hp.mul (expGrowth_coord j)).congr fun x => by
      rw [map_mul, MvPolynomial.eval_X]

private theorem expGrowth_exp_linear (c : ι → ℝ) :
    ExpGrowth (fun x => Real.exp (∑ j, c j * x j)) := by
  refine expGrowth_exp 0 (∑ k, |c k|) (Finset.sum_nonneg fun k _ => abs_nonneg (c k))
    fun x => ?_
  rw [zero_add, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc c j * x j ≤ |c j| * |x j| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ (∑ k, |c k|) * |x j| :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun k => |c k|) (fun k _ => abs_nonneg (c k))
            (Finset.mem_univ j)) (abs_nonneg _)

/-- Measurable functions of exponential growth are Gaussian-integrable (input to `lem:mombd`). -/
theorem ExpGrowth.integrable {F : (ι → ℝ) → ℝ} (hF : ExpGrowth F) (hm : Measurable F) :
    Integrable F (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  obtain ⟨C, B, -, hB, h⟩ := hF
  have h1 : Integrable (fun y : ℝ => Real.exp (B * |y|)) (gaussianReal 0 1) := by
    have := integrable_exp_abs_mul_abs (X := fun y : ℝ => y) (μ := gaussianReal 0 1) (t := B)
      (integrable_exp_mul_gaussianReal B) (integrable_exp_mul_gaussianReal (-B))
    rwa [abs_of_nonneg hB] at this
  have h2 : Integrable (fun x : ι → ℝ => C * ∏ j, Real.exp (B * |x j|))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    (Integrable.fintype_prod (μ := fun _ : ι => gaussianReal 0 1)
      (f := fun _ y => Real.exp (B * |y|)) fun _ => h1).const_mul C
  refine h2.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, ← Real.exp_sum, ← Finset.mul_sum]
  exact h x

end Growth

/-! ### Growth and measurability of the coordinate partition functions -/

private theorem expGrowth_phiExp {n : ℕ} (l : ℝ) (j : ↥(polymerIndices n)) :
    ExpGrowth (fun x : ↥(polymerIndices n) → ℝ => phiExp l (x j)) := by
  refine expGrowth_exp 0 |l| (abs_nonneg l) fun x => ?_
  have h1 : |x j| ≤ ∑ k, |x k| :=
    Finset.single_le_sum (f := fun k => |x k|) (fun k _ => abs_nonneg (x k))
      (Finset.mem_univ j)
  have h2 : l * x j ≤ |l| * |x j| := by rw [← abs_mul]; exact le_abs_self _
  have h3 : |l| * |x j| ≤ |l| * ∑ k, |x k| := mul_le_mul_of_nonneg_left h1 (abs_nonneg l)
  have h4 : 0 ≤ l ^ 2 / 2 := by positivity
  linarith

private theorem expGrowth_phiLin {n : ℕ} (l : ℝ) (j : ↥(polymerIndices n)) :
    ExpGrowth (fun x : ↥(polymerIndices n) → ℝ => phiLin l (x j)) :=
  ((expGrowth_const 1).add ((expGrowth_const l).mul (expGrowth_coord j))).congr fun _ => rfl

private theorem expGrowth_sitePr {n : ℕ} (T : Finset ℕ) (e : Fin (polymerLength n) → Bool)
    {φ : ℝ → ℝ} (hφ : ∀ j : ↥(polymerIndices n), ExpGrowth (fun x => φ (x j))) :
    ExpGrowth (sitePr n T e φ) :=
  expGrowth_prod Finset.univ fun j _ => expGrowth_ite _ (hφ j)

private theorem measurable_sitePr {n : ℕ} (T : Finset ℕ) (e : Fin (polymerLength n) → Bool)
    {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable (sitePr n T e φ) := by
  refine Finset.measurable_prod Finset.univ fun j _ => ?_
  by_cases h : j.1.1 ∈ T ∧ walkPosition e j.1.1 = j.1.2
  · simp only [ite_eq_left h]
    exact hφ.comp (measurable_pi_apply j)
  · simp only [ite_eq_right h]
    exact measurable_const

private theorem measurable_phiExp (l : ℝ) : Measurable (phiExp l) := by
  unfold phiExp
  fun_prop

private theorem measurable_phiLin (l : ℝ) : Measurable (phiLin l) := by
  unfold phiLin
  fun_prop

/-- The four coordinate partition functions are measurable with exponential growth (input to `lem:mombd`). -/
theorem coord_growth (n : ℕ) (l : ℝ) :
    (Measurable (coordR n l) ∧ ExpGrowth (coordR n l)) ∧
    (Measurable (coordS n l) ∧ ExpGrowth (coordS n l)) ∧
    (Measurable (coordQ n l) ∧ ExpGrowth (coordQ n l)) ∧
    (Measurable (coordH n l) ∧ ExpGrowth (coordH n l)) := by
  refine ⟨⟨measurable_finset_expect _ fun e _ => measurable_sitePr _ e (measurable_phiExp l),
      expGrowth_expect _ fun e _ => expGrowth_sitePr _ e (expGrowth_phiExp l)⟩,
    ⟨measurable_finset_expect _ fun e _ => measurable_sitePr _ e (measurable_phiExp l),
      expGrowth_expect _ fun e _ => expGrowth_sitePr _ e (expGrowth_phiExp l)⟩,
    ⟨measurable_finset_expect _ fun e _ => measurable_sitePr _ e (measurable_phiLin l),
      expGrowth_expect _ fun e _ => expGrowth_sitePr _ e (expGrowth_phiLin l)⟩,
    ⟨measurable_finset_expect _ fun e _ => measurable_finset_expect _ fun f _ =>
        ((measurable_sitePr _ e (measurable_phiExp l)).mul
          (measurable_sitePr _ f (measurable_phiExp l))).const_mul _,
      expGrowth_expect _ fun e _ => expGrowth_expect _ fun f _ =>
        (expGrowth_const _).mul ((expGrowth_sitePr _ e (expGrowth_phiExp l)).mul
          (expGrowth_sitePr _ f (expGrowth_phiExp l)))⟩⟩

/-! ### The law of the site readings -/

/-- White-noise cell readings have the product Gaussian law (finite-polymer input to `lem:mombd`). -/
theorem hasLaw_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} (hW : IsWhiteNoise P W) (n : ℕ) {τ : ℝ}
    (hτ : 0 < τ) :
    HasLaw (fun ω (j : ↥(polymerIndices n)) => W (polymerCellLp n τ j.val) ω)
      (coordGauss n) P := by
  set e : Fin (polymerIndices n).card ≃ ↥(polymerIndices n) := (polymerIndices n).equivFin.symm
  obtain ⟨-, hX⟩ := hasLaw_polymerCellLp Ω P W hW n τ hτ e
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (polymerIndices n).card → ℝ)).symm
      (stdGaussian (EuclideanSpace ℝ (Fin (polymerIndices n).card)))
      (Measure.pi fun _ => gaussianReal 0 1) :=
    MeasurePreserving.symm _ ⟨(MeasurableEquiv.toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  have h2 := measurePreserving_arrowCongr'
    (fun _ : Fin (polymerIndices n).card => gaussianReal 0 1)
    (fun _ : ↥(polymerIndices n) => gaussianReal 0 1) e (MeasurableEquiv.refl ℝ)
    (fun _ => MeasurePreserving.id _)
  have h3 := (h2.comp h1).comp_hasLaw hX
  convert h3 using 1
  funext ω j
  simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Equiv.arrowCongr, e]

end GreensCDRP.PolymerMoments

namespace GreensCDRP

open PolymerMoments

/-- Polynomial powers with a finite exponential tilt are integrable in the actual environment
(finite-polymer input to `lem:mombd`). -/
theorem integrable_polymer_gaussian_polynomial :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
    IsWhiteNoise P W → ∀ (n : ℕ) (τ : ℝ), 0 < τ →
      ∀ (m : ℕ) (p : Fin m → MvPolynomial ↥(polymerIndices n) ℝ)
        (r : Fin m → ℝ) (c : ↥(polymerIndices n) → ℝ),
      (∀ i, 0 ≤ r i) →
      Measurable (fun ω =>
        Real.exp (∑ j : ↥(polymerIndices n), c j * W (polymerCellLp n τ j.val) ω) *
          ∏ i, |MvPolynomial.eval
            (fun j : ↥(polymerIndices n) => W (polymerCellLp n τ j.val) ω) (p i)| ^ r i) ∧
      Integrable (fun ω =>
        Real.exp (∑ j : ↥(polymerIndices n), c j * W (polymerCellLp n τ j.val) ω) *
          ∏ i, |MvPolynomial.eval
            (fun j : ↥(polymerIndices n) => W (polymerCellLp n τ j.val) ω) (p i)| ^ r i) P := by
  intro Ω _ P W hW n τ hτ m p r c hr
  have hY : Measurable (fun ω (j : ↥(polymerIndices n)) => W (polymerCellLp n τ j.val) ω) :=
    measurable_pi_iff.2 fun j => hW.1 _
  have hev : ∀ i, Measurable fun x : ↥(polymerIndices n) → ℝ => MvPolynomial.eval x (p i) :=
    fun i => (MvPolynomial.continuous_eval (p i)).measurable
  have hFm : Measurable fun x : ↥(polymerIndices n) → ℝ =>
      Real.exp (∑ j, c j * x j) * ∏ i, |MvPolynomial.eval x (p i)| ^ r i := by
    refine Measurable.mul ?_ (Finset.measurable_prod _ fun i _ =>
      (continuous_abs.measurable.comp (hev i)).pow_const _)
    exact (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).const_mul _).exp
  have hFg : ExpGrowth fun x : ↥(polymerIndices n) → ℝ =>
      Real.exp (∑ j, c j * x j) * ∏ i, |MvPolynomial.eval x (p i)| ^ r i :=
    (expGrowth_exp_linear c).mul
      (expGrowth_prod _ fun i _ => (expGrowth_eval (p i)).rpow (hr i))
  exact ⟨hFm.comp hY, (hasLaw_coord hW n hτ).integrable_comp (hFg.integrable hFm)⟩

end GreensCDRP
