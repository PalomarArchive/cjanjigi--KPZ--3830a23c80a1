module

public import HermiteSobolev.Hermite.GaussianSchwartz
public import HermiteSobolev.Frozen.Hermite.Hermite
public import HermiteSobolev.Frozen.Hermite.CreationSchwartz
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Schwartz representatives of the Hermite formula

Scaling the Gaussian and iterating the creation operator gives Schwartz
representatives of the literal Hermite formula in `sec:WNsetting`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace HermiteSobolev

private theorem creation_iterate_coe (e : SchwartzMap ℝ ℝ) (n : ℕ) :
    ⇑((creationSchwartz^[n]) e) =
    ((fun f : ℝ → ℝ => fun y => y * f y - deriv f y)^[n]) (⇑e) := by
  -- Each bundled creation step agrees with multiplication minus differentiation.
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    ext x
    simp only [creationSchwartz, sub_apply, SchwartzMap.smulLeftCLM_apply_apply (g := fun x : ℝ => x) (by fun_prop),
      SchwartzMap.derivCLM_apply, smul_eq_mul]
    rw [ih]

/-- Hermite functions are normalized Schwartz creation iterates (`sec:WNsetting`). -/
theorem hermite_eq_creation_iterate :
    ∃ e₀ : SchwartzMap ℝ ℝ, (∀ x, e₀ x = groundHermite x) ∧
      ∀ (n : ℕ) (x : ℝ), hermite n x =
        ((Real.rpow 2 ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ))⁻¹ •
          (creationSchwartz^[n]) e₀) x := by
  -- Scale the Gaussian Schwartz representative to the prescribed ground state.
  obtain ⟨g, hg, _⟩ := exists_unique_gaussian_schwartz (1 / 2) (by norm_num)
  let e₀ : SchwartzMap ℝ ℝ := (Real.pi ^ (1 / 4 : ℝ))⁻¹ • g
  have he₀ : ∀ x, e₀ x = groundHermite x := by
    intro x
    change (Real.pi ^ (1 / 4 : ℝ))⁻¹ * g x = _
    rw [hg]
    unfold groundHermite
    congr 2
    ring
  refine ⟨e₀, he₀, ?_⟩
  -- Compare the bundled and plain-function creation iterates.
  intro n x
  unfold hermite
  change _ = (Real.rpow 2 ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ))⁻¹ * _
  rw [← funext he₀, ← creation_iterate_coe]

/-- Hermite functions have unique Schwartz representatives (`sec:WNsetting`). -/
theorem exists_unique_hermite_schwartz (n : ℕ) :
    ∃! e : SchwartzMap ℝ ℝ, ∀ x, e x = hermite n x := by
  -- The normalized creation iterate supplies existence.
  obtain ⟨e₀, _, he⟩ := hermite_eq_creation_iterate
  let e : SchwartzMap ℝ ℝ :=
    (Real.rpow 2 ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ))⁻¹ •
      (creationSchwartz^[n]) e₀
  have he' : ∀ x, e x = hermite n x := fun x => (he n x).symm
  -- Pointwise agreement gives uniqueness in Schwartz space.
  exact ⟨e, he', fun f hf => SchwartzMap.ext fun x => (hf x).trans (he' x).symm⟩


end HermiteSobolev
