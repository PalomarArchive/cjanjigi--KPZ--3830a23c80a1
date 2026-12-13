module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Run 080 intake: ga_L1c

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.Law.L2Limit`.

Origin: Run 078 (drafting), audited in Run 080 (group GA-L); calibration written in the audit
-/

public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

/-- Coordinatewise convergence in `L²` of a finite vector gives convergence in measure of the
vector of representatives. -/
private theorem tendstoInMeasure_pi_of_tendsto_L2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (X : ℕ → Fin n → Lp ℝ 2 P) (V : Fin n → Lp ℝ 2 P)
    (hX : ∀ j, Tendsto (fun m => X m j) atTop (𝓝 (V j))) :
    TendstoInMeasure P (fun m ω j => (X m j : Ω → ℝ) ω) atTop
      (fun ω j => (V j : Ω → ℝ) ω) := by
  have hj : ∀ j, TendstoInMeasure P (fun m => (X m j : Ω → ℝ)) atTop (V j : Ω → ℝ) :=
    fun j => tendstoInMeasure_of_tendsto_Lp (hX j)
  intro ε hε
  have hsub : ∀ m, {ω | ε ≤ edist (fun j => (X m j : Ω → ℝ) ω) (fun j => (V j : Ω → ℝ) ω)} ⊆
      ⋃ j, {ω | ε ≤ edist ((X m j : Ω → ℝ) ω) ((V j : Ω → ℝ) ω)} := by
    intro m ω hω
    simp only [Set.mem_ofPred_eq, edist_pi_def] at hω
    obtain ⟨j, -, hj⟩ := (Finset.le_sup_iff hε).1 hω
    exact Set.mem_iUnion.2 ⟨j, hj⟩
  have hsum : Tendsto (fun m => ∑ j, P {ω | ε ≤ edist ((X m j : Ω → ℝ) ω) ((V j : Ω → ℝ) ω)})
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hj j ε hε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    (fun m => (measure_mono (hsub m)).trans (measure_iUnion_fintype_le _ _))

/-- The vector of representatives of finitely many `L²` classes is almost everywhere
measurable. -/
private theorem aemeasurable_pi_Lp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (V : Fin n → Lp ℝ 2 P) : AEMeasurable (fun ω j => (V j : Ω → ℝ) ω) P :=
  AEMeasurable.of_eval fun j => (Lp.aestronglyMeasurable (V j)).aemeasurable

theorem identDistrib_of_tendsto_L2 {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (n : ℕ) (X : ℕ → Fin n → Lp ℝ 2 P) (Y : ℕ → Fin n → Lp ℝ 2 P')
    (V : Fin n → Lp ℝ 2 P) (V' : Fin n → Lp ℝ 2 P')
    (hX : ∀ j, Tendsto (fun m => X m j) atTop (𝓝 (V j)))
    (hY : ∀ j, Tendsto (fun m => Y m j) atTop (𝓝 (V' j)))
    (h : ∀ m, IdentDistrib (fun ω j => (X m j : Ω → ℝ) ω)
      (fun ω j => (Y m j : Ω' → ℝ) ω) P P') :
    IdentDistrib (fun ω j => (V j : Ω → ℝ) ω)
      (fun ω j => (V' j : Ω' → ℝ) ω) P P' := by
  have h1 := (tendstoInMeasure_pi_of_tendsto_L2 X V hX).tendstoInDistribution
    (fun m => aemeasurable_pi_Lp (X m))
  have h2 := (tendstoInMeasure_pi_of_tendsto_L2 Y V' hY).tendstoInDistribution
    (fun m => aemeasurable_pi_Lp (Y m))
  have h3 : TendstoInDistribution (fun m ω j => (X m j : Ω → ℝ) ω) atTop
      (fun ω j => (V' j : Ω' → ℝ) ω) (fun _ => P) P' := by
    refine ⟨fun m => aemeasurable_pi_Lp (X m), aemeasurable_pi_Lp V', ?_⟩
    have e : (fun m => (⟨P.map (fun ω j => (X m j : Ω → ℝ) ω), inferInstance⟩ :
        ProbabilityMeasure (Fin n → ℝ))) =
        fun m => ⟨P'.map (fun ω j => (Y m j : Ω' → ℝ) ω), inferInstance⟩ := by
      funext m
      exact Subtype.ext (h m).map_eq
    rw [e]
    exact h2.tendsto
  exact ⟨aemeasurable_pi_Lp V, aemeasurable_pi_Lp V', tendstoInDistribution_unique _ h1 h3⟩

end GaussianAnalysis
end
