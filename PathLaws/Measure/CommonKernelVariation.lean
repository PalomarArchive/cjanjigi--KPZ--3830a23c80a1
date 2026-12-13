module

public import PathLaws.Measure.ScheffeTV
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Contraction of full signed variation under a common Markov kernel. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace PathLaws

/-- Applying the same Markov kernel to two finite measures contracts the full
signed total variation mass, as used in `thm:hyp`. -/
theorem totalVariation_comp_sub_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ((κ ∘ₘ μ).toSignedMeasure - (κ ∘ₘ ν).toSignedMeasure).totalVariation univ ≤
      (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation univ := by
  let s := μ.toSignedMeasure - ν.toSignedMeasure
  let p := s.toJordanDecomposition.posPart
  let q := s.toJordanDecomposition.negPart
  -- The Jordan decomposition gives an equality of positive measures.
  have hj : p.toSignedMeasure - q.toSignedMeasure =
      μ.toSignedMeasure - ν.toSignedMeasure :=
    s.toSignedMeasure_toJordanDecomposition
  have hbalance : p + ν = μ + q := by
    apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
    simp only [Measure.toSignedMeasure_add]
    exact sub_eq_sub_iff_add_eq_add.mp hj
  -- Composition preserves that equality, hence the signed differences agree.
  have hcomp : (κ ∘ₘ μ).toSignedMeasure - (κ ∘ₘ ν).toSignedMeasure =
      (κ ∘ₘ p).toSignedMeasure - (κ ∘ₘ q).toSignedMeasure := by
    have hm := congrArg (fun ρ : Measure X ↦ κ ∘ₘ ρ) hbalance
    have h := Measure.toSignedMeasure_congr hm
    simp only [Measure.comp_add, Measure.toSignedMeasure_add] at h
    exact (sub_eq_sub_iff_add_eq_add.mpr h).symm
  -- Variation is subadditive, and Markov kernels preserve both Jordan masses.
  rw [hcomp, SignedMeasure.totalVariation_eq_variation]
  calc
    _ ≤ ((κ ∘ₘ p).toSignedMeasure.variation +
        (κ ∘ₘ q).toSignedMeasure.variation) univ :=
      VectorMeasure.variation_sub_le univ
    _ = s.totalVariation univ := by
      simp only [Measure.variation_toSignedMeasure, Measure.add_apply,
        Measure.comp_apply_univ, SignedMeasure.totalVariation, p, q]

/-- Total variation convergence is preserved by a common Markov kernel, even
when that kernel varies along the sequence, as used in `thm:hyp` and the
common-bridge comparisons in `lm:sem-pol` and `th:weak-cv`. -/
theorem tendsto_totalVariation_comp_sub_of_tendsto
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : ℕ → Kernel X Y) [∀ n, IsMarkovKernel (κ n)]
    (P Q : ℕ → ProbabilityMeasure X)
    (h : Tendsto (fun n ↦ ((P n : Measure X).toSignedMeasure -
      (Q n : Measure X).toSignedMeasure).totalVariation univ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (((κ n) ∘ₘ (P n : Measure X)).toSignedMeasure -
      ((κ n) ∘ₘ (Q n : Measure X)).toSignedMeasure).totalVariation univ)
      atTop (𝓝 0) := by
  -- Squeeze the output variation between zero and the input variation.
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ bot_le) (fun n ↦ totalVariation_comp_sub_le (κ n) _ _)

/-- Scheffé convergence of probability densities remains total variation
convergence after applying a common, possibly varying, Markov kernel, as used
for density and common-bridge comparisons in `lm:sem-pol` and `th:weak-cv`. -/
theorem tendsto_totalVariation_comp_of_ae_tendsto_density
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : ℕ → Kernel X Y) [∀ n, IsMarkovKernel (κ n)]
    (μ : Measure X) (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X)
    (f : ℕ → X → ℝ) (g : X → ℝ)
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hfn : ∀ n, 0 ≤ᵐ[μ] f n) (hgn : 0 ≤ᵐ[μ] g)
    (hP : ∀ n, (P n : Measure X) = μ.withDensity (fun x ↦ ENNReal.ofReal (f n x)))
    (hQ : (Q : Measure X) = μ.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ (((κ n) ∘ₘ (P n : Measure X)).toSignedMeasure -
      ((κ n) ∘ₘ (Q : Measure X)).toSignedMeasure).totalVariation univ)
      atTop (𝓝 0) := by
  -- Scheffé supplies input convergence; contraction transfers it to the output.
  exact tendsto_totalVariation_comp_sub_of_tendsto κ P (fun _ ↦ Q)
    (tendsto_totalVariation_of_ae_tendsto_density μ P Q f g hf hg hfn hgn hP hQ hlim)

end PathLaws
