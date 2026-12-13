module

public import PathLaws.Polymer.OCY.TodaNormalizedRowLink
public import PathLaws.Polymer.OCY.TodaRowLiftGenerator

@[expose] public section

/-! # Compact tests for the normalized Toda row link

The compact-test domain extends `exists_whittaker_row_link_generator_intertwining`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology ENNReal

namespace PathLaws.Polymer.OCY

/-- The normalized row link preserves compact support of smooth tests, retaining all
certificates of `exists_whittaker_row_link_generator_intertwining`. -/
theorem toda_normalized_row_link_compact_test (n : ℕ)
    (ψU : TodaState (n + 1) → ℝ) (ψL : TodaState n → ℝ)
    (hψU : ∀ x, whittaker_value (n + 1) x (ψU x))
    (hψL : ∀ y, whittaker_value n y (ψL y)) :
    let E := TodaState (n + 1) × TodaState n
    let X := fun j : Fin (n + 2) => (Pi.single j 1, (0 : TodaState n))
    let Y := fun i : Fin (n + 1) => ((0 : TodaState (n + 1)), Pi.single i 1)
    let a := fun (p : E) (i : Fin (n + 1)) => Real.exp (p.2 i - p.1 i.castSucc)
    let b := fun (p : E) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let q := fun p => Real.exp (-∑ i, (a p i + b p i))
    let d : E → TodaState (n + 1) := fun p =>
      (Fin.snoc (b p) 0 : TodaState (n + 1)) - Fin.cons 0 (b p)
    let γ := fun (y : TodaState n) (i : Fin (n + 1)) =>
      fderiv ℝ ψL y (Pi.single i 1) / ψL y
    let density := fun x y => q (x, y) * ψL y / ψU x
    let G := fun (f : E → ℝ) (p : E) =>
      (1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
        fderiv ℝ (fun z => fderiv ℝ f z (X j)) p (X j)) +
        ∑ i : Fin (n + 1), fderiv ℝ (fun z => fderiv ℝ f z (Y i)) p (Y i)) +
      (∑ i : Fin (n + 1), fderiv ℝ (fun z => fderiv ℝ f z (X i.castSucc)) p (Y i)) +
      (∑ j : Fin (n + 2), d p j * fderiv ℝ f p (X j)) +
      ∑ i : Fin (n + 1), γ p.2 i * (fderiv ℝ f p (Y i) + fderiv ℝ f p (X i.castSucc))
    ∃ Λ : Kernel (TodaState (n + 1)) E, IsMarkovKernel Λ ∧
      (∀ x, Λ x = ((volume : Measure (TodaState n)).withDensity
        (fun y => ENNReal.ofReal (density x y))).map (fun y => (x, y))) ∧
      (∀ x, (Λ x).map Prod.fst = Measure.dirac x) ∧
      ∀ (f : E → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        let F := fun x => ∫ p, f p ∂Λ x
        ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ ∀ x,
          Integrable f (Λ x) ∧ Integrable (G f) (Λ x) ∧
          Integrable (fun y => density x y * f (x, y)) ∧
          Integrable (fun y => density x y * G f (x, y)) ∧
          F x = (∫ y, density x y * f (x, y)) ∧
          (∫ p, G f p ∂Λ x) = (∫ y, density x y * G f (x, y)) ∧
          toda_generator_value (n + 1) ψU F x (∫ p, G f p ∂Λ x) := by
  classical
  intro E X Y a b q d γ density G
  -- Reuse the normalized link and its generator certificates.
  obtain ⟨_, Λ, hmarkov, hfiber, hfst, hlink⟩ :=
    exists_whittaker_row_link_generator_intertwining n ψU ψL hψU hψL
  refine ⟨Λ, hmarkov, hfiber, hfst, ?_⟩
  intro f hf hfc F
  obtain ⟨hF, hcert⟩ := hlink f hf hfc
  -- The first projection of the closed support is compact and therefore closed.
  have hproj : IsCompact (Prod.fst '' tsupport f) := hfc.image continuous_fst
  have hsub : tsupport F ⊆ Prod.fst '' tsupport f := by
    apply closure_minimal _ hproj.isClosed
    intro x hx
    by_contra hnot
    have hz (y : TodaState n) : f (x, y) = 0 := by
      by_contra hy
      exact hnot ⟨(x, y), subset_closure hy, rfl⟩
    have he := (hcert x).2.2.2.2.1
    dsimp only at he
    have : F x = 0 := by
      change (∫ p, f p ∂Λ x) = 0
      rw [he]
      simp only [hz, mul_zero, integral_zero]
    exact hx this
  -- Assemble the compact-support certificate with the original conclusions.
  exact ⟨hF, hproj.of_isClosed_subset isClosed_closure hsub, hcert⟩

end PathLaws.Polymer.OCY
