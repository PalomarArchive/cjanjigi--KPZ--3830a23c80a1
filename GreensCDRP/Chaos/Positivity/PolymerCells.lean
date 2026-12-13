module

public import GreensCDRP.Chaos.Positivity.PolymerObjects
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import GaussianAnalysis.Law.Orthonormal
import Mathlib.Tactic

/-! # Polymer cells and Gaussian coordinates

Discrete approximation for the moment input cited in `lem:mombd`.
-/

open MeasureTheory RandomWalk
open scoped BigOperators ENNReal

@[expose] public section

namespace GreensCDRP

/-- A polymer site has the parity of its time. -/
private theorem even_of_mem_polymerIndices {n : ℕ} {j : ℕ × ℤ} (hj : j ∈ polymerIndices n) :
    Even ((j.1 : ℤ) + j.2) := by
  simp only [polymerIndices, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_filter] at hj
  obtain ⟨i, -, z, ⟨-, hev⟩, rfl⟩ := hj
  exact hev

private theorem polymerMesh_pos {n : ℕ} {τ : ℝ} (hτ : 0 < τ) : 0 < polymerMesh n τ := by
  unfold polymerMesh polymerLength
  positivity

/-- Distinct reachable sites have disjoint cells, including equal-time parity separation
in the discrete approximation for `lem:mombd`. -/
theorem disjoint_polymerCell :
    ∀ (n : ℕ) (τ : ℝ), 0 < τ → ∀ j ∈ polymerIndices n, ∀ l ∈ polymerIndices n,
      j ≠ l → Disjoint (polymerCell n τ j) (polymerCell n τ l) := by
  intro n τ hτ j hj l hl hjl
  have hε : 0 < polymerMesh n τ := polymerMesh_pos hτ
  have hs : 0 < Real.sqrt (polymerMesh n τ) := Real.sqrt_pos.2 hε
  obtain ⟨r, hr⟩ := even_of_mem_polymerIndices hj
  obtain ⟨r', hr'⟩ := even_of_mem_polymerIndices hl
  rw [Set.disjoint_left]
  rintro ⟨t, y⟩ h1 h2
  simp only [polymerCell, Set.mem_prod, Set.mem_Ico] at h1 h2
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := h1
  obtain ⟨⟨c1, c2⟩, d1, d2⟩ := h2
  have hi1 : ((j.1 : ℝ) - 1) < l.1 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt a1 c2) hε.le
  have hi2 : ((l.1 : ℝ) - 1) < j.1 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt c1 a2) hε.le
  have hz1 : ((j.2 : ℝ) - 1) < l.2 + 1 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt b1 d2) hs.le
  have hz2 : ((l.2 : ℝ) - 1) < j.2 + 1 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt d1 b2) hs.le
  have hi1' : (j.1 : ℤ) - 1 < l.1 := by exact_mod_cast hi1
  have hi2' : (l.1 : ℤ) - 1 < j.1 := by exact_mod_cast hi2
  have hz1' : j.2 - 1 < l.2 + 1 := by exact_mod_cast hz1
  have hz2' : l.2 - 1 < j.2 + 1 := by exact_mod_cast hz2
  apply hjl
  have h1 : j.1 = l.1 := by omega
  have h2 : j.2 = l.2 := by omega
  exact Prod.ext h1 h2

/-- Distinct site tuples have disjoint product cells in the approximation for `lem:mombd`. -/
theorem disjoint_pi_polymerCell {n k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {a b : Fin k → ↥(polymerIndices n)} (hab : a ≠ b) :
    Disjoint (Set.univ.pi (fun j => polymerCell n τ (a j).val))
      (Set.univ.pi (fun j => polymerCell n τ (b j).val)) := by
  classical
  -- A differing coordinate separates the two product cells.
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hab
  exact Set.disjoint_univ_pi.2 ⟨j, disjoint_polymerCell n τ hτ _ (a j).property
    _ (b j).property (fun h => hj (Subtype.ext h))⟩

/-- The area of the half-open cell in the discrete approximation for `lem:mombd`. -/
theorem volume_polymerCell :
    ∀ (n : ℕ) (τ : ℝ), 0 < τ → ∀ j : ℕ × ℤ,
      volume (polymerCell n τ j) = ENNReal.ofReal (polymerCellVolume n τ) := by
  intro n τ hτ j
  have hε : 0 < polymerMesh n τ := polymerMesh_pos hτ
  have hs : 0 < Real.sqrt (polymerMesh n τ) := Real.sqrt_pos.2 hε
  rw [polymerCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by nlinarith)]
  congr 1
  unfold polymerCellVolume
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hε, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  ring

/-- The exposed class in the approximation for `lem:mombd` is the normalized cell indicator
almost everywhere. -/
theorem coeFn_polymerCellLp :
    ∀ (n : ℕ) (τ : ℝ) (j : ℕ × ℤ),
      (polymerCellLp n τ j : (ℝ × ℝ) → ℝ) =ᵐ[volume]
        (polymerCell n τ j).indicator
          (fun _ => (Real.sqrt (polymerCellVolume n τ))⁻¹) := by
  intro n τ j
  unfold polymerCellLp
  filter_upwards [Lp.coeFn_smul (Real.sqrt (polymerCellVolume n τ))⁻¹
      (indicatorConstLp 2 (measurableSet_polymerCell n τ j) (volume_polymerCell_ne_top n τ j)
        (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_polymerCell n τ j)
      (hμs := volume_polymerCell_ne_top n τ j) (c := (1 : ℝ))] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  by_cases hx : x ∈ polymerCell n τ j <;> simp [hx]

/-- The normalized cells in the approximation for `lem:mombd` form an orthonormal family. -/
theorem orthonormal_polymerCellLp :
    ∀ (n : ℕ) (τ : ℝ), 0 < τ →
      Orthonormal ℝ (fun j : ↥(polymerIndices n) => polymerCellLp n τ j.val) := by
  intro n τ hτ
  classical
  have hε : 0 < polymerMesh n τ := polymerMesh_pos hτ
  have hv : 0 < polymerCellVolume n τ := by
    unfold polymerCellVolume
    have := Real.rpow_pos_of_pos hε (3 / 2 : ℝ)
    positivity
  have key : ∀ j l : ℕ × ℤ, inner ℝ (polymerCellLp n τ j) (polymerCellLp n τ l) =
      (polymerCellVolume n τ)⁻¹ * volume.real (polymerCell n τ j ∩ polymerCell n τ l) := by
    intro j l
    unfold polymerCellLp
    rw [real_inner_smul_left, real_inner_smul_right,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (measurableSet_polymerCell n τ j)
        (measurableSet_polymerCell n τ l) (volume_polymerCell_ne_top n τ j)
        (volume_polymerCell_ne_top n τ l), ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hv.le]
  rw [orthonormal_iff_ite]
  intro a b
  split_ifs with h
  · subst h
    rw [key, Set.inter_self, measureReal_def, volume_polymerCell n τ hτ,
      ENNReal.toReal_ofReal hv.le, inv_mul_cancel₀ hv.ne']
  · rw [key, (disjoint_polymerCell n τ hτ a.1 a.2 b.1 b.2
      (fun h' => h (Subtype.ext h'))).inter_eq, measureReal_empty, mul_zero]

/-- Every enumeration of the cells used for `lem:mombd` gives the same standard Gaussian law. -/
theorem hasLaw_polymerCellLp :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
    IsWhiteNoise P W → ∀ (n : ℕ) (τ : ℝ), 0 < τ →
      ∀ e : Fin (polymerIndices n).card ≃ ↥(polymerIndices n),
        Measurable (fun ω => WithLp.toLp 2 (fun j => W (polymerCellLp n τ (e j).val) ω)) ∧
        ProbabilityTheory.HasLaw
          (fun ω => WithLp.toLp 2 (fun j => W (polymerCellLp n τ (e j).val) ω))
          (ProbabilityTheory.stdGaussian
            (EuclideanSpace ℝ (Fin (polymerIndices n).card))) P := by
  intro Ω _ P W hW n τ hτ e
  refine ⟨?_, ?_⟩
  · exact (MeasurableEquiv.toLp 2 (Fin (polymerIndices n).card → ℝ)).measurable.comp
      (f := fun ω => (fun j => W (polymerCellLp n τ (e j).val) ω))
      (measurable_pi_iff.2 fun j => hW.1 _)
  · exact GaussianAnalysis.isIsonormalProcess_hasLaw_orthonormal P W hW _
      (fun j => polymerCellLp n τ (e j).val)
      ((orthonormal_polymerCellLp n τ hτ).comp e e.injective)

end GreensCDRP

end
