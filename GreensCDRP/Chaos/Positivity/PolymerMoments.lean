module

public import GreensCDRP.Chaos.Positivity.PolymerMomentIntegrability
import Mathlib.Tactic

/-!
# Finite-polymer moment transfers to the white-noise environment

The finite-polymer input to `lem:mombd`: identify the actual partition functions
with their Gaussian coordinate formulas, transfer the coordinate moments, and
combine exponential-growth bounds for arbitrary nonnegative mixed powers.
-/

@[expose] public section

open MeasureTheory RandomWalk ProbabilityTheory
open scoped BigOperators ENNReal

namespace GreensCDRP

open PolymerMoments

private theorem transfer_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Y : Ω → ↥(polymerIndices n) → ℝ} (hY : HasLaw Y (coordGauss n) P)
    {F : (↥(polymerIndices n) → ℝ) → ℝ} {v : ℝ}
    (hF : Integrable F (coordGauss n) ∧ ∫ x, F x ∂(coordGauss n) = v) :
    Integrable (fun ω => F (Y ω)) P ∧ ∫ ω, F (Y ω) ∂P = v :=
  ⟨hY.integrable_comp hF.1, (hY.integral_comp hF.1.aestronglyMeasurable).trans hF.2⟩


/-- The finite-polymer partition function is strictly positive (input to `lem:mombd`). -/
theorem polymerPartition_pos :
    ∀ (n : ℕ) (l : ℝ) (g : (ℕ × ℤ) → ℝ), 0 < polymerPartition n l g := by
  intro n l g
  unfold polymerPartition
  exact Finset.expect_pos (fun e _ => Real.exp_pos _) (bridges_nonempty n)


/-- The four finite-polymer partition functions are measurable (input to `lem:mombd`). -/
theorem measurable_polymerPartitions :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
    IsWhiteNoise P W → ∀ (n : ℕ) (τ l : ℝ),
      let G := fun ω j => W (polymerCellLp n τ j) ω
      Measurable (fun ω => polymerPartition n l (G ω)) ∧
      Measurable (fun ω => polymerInteriorPartition n l (G ω)) ∧
      Measurable (fun ω => polymerLinearPartition n l (G ω)) ∧
      Measurable (fun ω => polymerOverlapPartition n l (G ω)) := by
  intro Ω _ P W hW n τ l G
  have hY : Measurable (fun ω (j : ↥(polymerIndices n)) => W (polymerCellLp n τ j.val) ω) :=
    measurable_pi_iff.2 fun j => hW.1 _
  obtain ⟨⟨hR, -⟩, ⟨hS, -⟩, ⟨hQ, -⟩, ⟨hH, -⟩⟩ := coord_growth n l
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [polymerPartition_eq]
    exact hR.comp hY
  · simp only [polymerInteriorPartition_eq]
    exact hS.comp hY
  · simp only [polymerLinearPartition_eq]
    exact hQ.comp hY
  · simp only [polymerOverlapPartition_eq]
    exact hH.comp hY

/-- Annealed, overlap, interior and mixed second moments in the actual common environment
(finite-polymer input to `lem:mombd`). -/
theorem polymerPartition_moments :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
    IsWhiteNoise P W → ∀ (n : ℕ) (τ l : ℝ), 0 < τ →
      let G := fun ω j => W (polymerCellLp n τ j) ω
      let R := fun ω => polymerPartition n l (G ω)
      let S := fun ω => polymerInteriorPartition n l (G ω)
      let Q := fun ω => polymerLinearPartition n l (G ω)
      let H := fun ω => polymerOverlapPartition n l (G ω)
      (∀ p q r s : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 ≤ s →
        Measurable (fun ω => |R ω| ^ p * |S ω| ^ q * |Q ω| ^ r * |H ω| ^ s) ∧
        Integrable (fun ω => |R ω| ^ p * |S ω| ^ q * |Q ω| ^ r * |H ω| ^ s) P) ∧
      (Integrable R P ∧ ∫ ω, R ω ∂P = 1) ∧
      (Integrable (fun ω => R ω ^ 2) P ∧
        ∫ ω, R ω ^ 2 ∂P =
          𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
            Real.exp (l ^ 2 * (polymerOverlap n e f : ℝ))) ∧
      (Integrable H P ∧
        ∫ ω, H ω ∂P =
          𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
            (polymerOverlap n e f : ℝ) *
              Real.exp (l ^ 2 * (polymerOverlap n e f : ℝ))) ∧
      (Integrable (fun ω => S ω ^ 2) P ∧
        ∫ ω, S ω ^ 2 ∂P =
          𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
            Real.exp (l ^ 2 * (polymerInteriorOverlap n e f : ℝ))) ∧
      (Integrable (fun ω => Q ω ^ 2) P ∧
        ∫ ω, Q ω ^ 2 ∂P =
          𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
            (1 + l ^ 2) ^ polymerInteriorOverlap n e f) ∧
      (Integrable (fun ω => S ω * Q ω) P ∧
        ∫ ω, S ω * Q ω ∂P =
          𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
            (1 + l ^ 2) ^ polymerInteriorOverlap n e f) ∧
      (Integrable (fun ω => R ω * S ω) P ∧
        ∫ ω, R ω * S ω ∂P =
          𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
            Real.exp (l ^ 2 * (polymerInteriorOverlap n e f : ℝ))) := by
  intro Ω _ P W hW n τ l hτ G R S Q H
  -- Read the actual cell environment in independent Gaussian coordinates.
  have hY := hasLaw_coord hW n hτ
  have hYm : Measurable (fun ω (j : ↥(polymerIndices n)) => W (polymerCellLp n τ j.val) ω) :=
    measurable_pi_iff.2 fun j => hW.1 _
  -- Identify each actual partition function with the same coordinate environment.
  have hR : R = fun ω => coordR n l (fun j => W (polymerCellLp n τ j.val) ω) :=
    funext fun ω => polymerPartition_eq n l (G ω)
  have hS : S = fun ω => coordS n l (fun j => W (polymerCellLp n τ j.val) ω) :=
    funext fun ω => polymerInteriorPartition_eq n l (G ω)
  have hQ : Q = fun ω => coordQ n l (fun j => W (polymerCellLp n τ j.val) ω) :=
    funext fun ω => polymerLinearPartition_eq n l (G ω)
  have hH : H = fun ω => coordH n l (fun j => W (polymerCellLp n τ j.val) ω) :=
    funext fun ω => polymerOverlapPartition_eq n l (G ω)
  rw [hR, hS, hQ, hH]
  obtain ⟨⟨mR, gR⟩, ⟨mS, gS⟩, ⟨mQ, gQ⟩, ⟨mH, gH⟩⟩ := coord_growth n l
  -- Transfer the seven coordinate moment identities by their common law.
  refine ⟨fun p q r s hp hq hr hs => ?_, transfer_coord hY (coord_R n l),
    transfer_coord hY (coord_R_sq n l), transfer_coord hY (coord_H n l),
    transfer_coord hY (coord_S_sq n l), transfer_coord hY (coord_Q_sq n l),
    transfer_coord hY (coord_SQ n l), transfer_coord hY (coord_RS n l)⟩
  -- Nonnegative mixed powers remain measurable and have exponential growth.
  have hFm : Measurable fun x : ↥(polymerIndices n) → ℝ =>
      |coordR n l x| ^ p * |coordS n l x| ^ q * |coordQ n l x| ^ r * |coordH n l x| ^ s :=
    (((continuous_abs.measurable.comp mR).pow_const p).mul
      ((continuous_abs.measurable.comp mS).pow_const q)).mul
      ((continuous_abs.measurable.comp mQ).pow_const r) |>.mul
      ((continuous_abs.measurable.comp mH).pow_const s)
  have hFg : ExpGrowth fun x : ↥(polymerIndices n) → ℝ =>
      |coordR n l x| ^ p * |coordS n l x| ^ q * |coordQ n l x| ^ r * |coordH n l x| ^ s :=
    (((gR.rpow hp).mul (gS.rpow hq)).mul (gQ.rpow hr)).mul (gH.rpow hs)
  exact ⟨hFm.comp hYm, hY.integrable_comp (hFg.integrable hFm)⟩

end GreensCDRP
