module

public import GreensCDRP.Frozen.Assumptions.KolmogorovChentsovIndexSet
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import GreensCDRP.Continuity.Provider.KolmogorovChentsovAnisotropic
import GreensCDRP.Continuity.KCSets
import GreensCDRP.Continuity.KCRoundNest
import Mathlib.Tactic

/-!
# The anisotropic Kolmogorov–Chentsov bound for a supplied continuous process

Proposed helper (Run 105 intake audit HC): the PROVED anisotropic Kolmogorov–Chentsov theorem
(`thm:KC` with E7) applied to a process that is already continuous on the index set. The
continuous modification that the theorem constructs agrees almost surely with the process on
the countable dyadic points, hence everywhere by continuity and density, so the moment bound
for the Hölder ratio holds for the process itself. This is the printed modification-consistency
step of the proof of `prop:rncont` (lines 991–994 and 1006), written once for the five
`prop:rncont` assemblies and the same-order estimate H33.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP

universe u

/-- The anisotropic Kolmogorov–Chentsov moment bound for an almost surely continuous process on
the index set `kolmogorovChentsovIndexSet m δ`: increments of order `ν` bounded by `A ∑ |sᵢ - rᵢ|^{τᵢ}` give,
for every `σ` below the corrected thresholds `τᵢ (1 - ∑ⱼ τⱼ⁻¹) / ν`, the bound `A · C(σ)` for
the `ν`-th moment of the Hölder ratio supremum of the process itself. The constant is chosen
before `δ` and the probability space. -/
theorem kc_continuous_holder_moment_le :
    ∀ (m : ℕ) (τ : Fin (m + 2) → ℝ) (ν : ℝ), (∀ i, ((m + 2 : ℕ) : ℝ) < τ i) → 0 < ν →
    ∃ C : (Fin (m + 2) → ℝ) → ℝ,
    ∀ δ : ℝ, δ ∈ Set.Ico 0 1 →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Ω → ↥(kolmogorovChentsovIndexSet m δ) → ℝ),
      (∀ᵐ ω ∂P, Continuous (F ω)) → (∀ r, Measurable fun ω => F ω r) →
    ∀ A : ℝ, 0 ≤ A →
      (∀ r s : ↥(kolmogorovChentsovIndexSet m δ),
        ∫⁻ ω, ENNReal.ofReal |F ω s - F ω r| ^ ν ∂P ≤
          ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ τ i)) →
    ∀ σ : Fin (m + 2) → ℝ,
      (∀ i, σ i ∈ Set.Ioo 0 (τ i * (1 - ∑ j, (τ j)⁻¹) / ν)) →
      (∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovIndexSet m δ)) (s : ↥(kolmogorovChentsovIndexSet m δ)) (_ : r ≠ s),
          ENNReal.ofReal (|F ω s - F ω r| / ∑ i, |s.1 i - r.1 i| ^ σ i)) ^ ν ∂P) ≤
        ENNReal.ofReal (A * C σ) := by
  intro m τ ν hτ hν
  obtain ⟨C, hC⟩ := GreensCDRP.Provider.kolmogorov_chentsov_anisotropic m (fun i => τ i - ((m + 2 : ℕ) : ℝ)) ν
    (fun i => sub_pos.mpr (hτ i)) hν
  refine ⟨C, ?_⟩
  intro δ hδ Ω _ P _ F hFc hFm A hA hinc σ hσ
  have he : ∀ i, ((m + 2 : ℕ) : ℝ) + (τ i - ((m + 2 : ℕ) : ℝ)) = τ i := fun i => by ring
  let X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → ℝ := fun r ω =>
    F ω ⟨r.1, kcDyadicSet_subset_kcIndexSet m δ r.2⟩
  have hXm : ∀ r, Measurable (X r) := fun r => hFm _
  have hXinc : ∀ r s : ↥(kolmogorovChentsovDyadicSet m δ),
      ∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X r ω) ^ ν) ∂P ≤
        ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ (((m + 2 : ℕ) : ℝ) +
          (τ i - ((m + 2 : ℕ) : ℝ)))) := by
    intro r s
    simp only [he]
    refine le_trans (le_of_eq ?_) (hinc ⟨r.1, kcDyadicSet_subset_kcIndexSet m δ r.2⟩
      ⟨s.1, kcDyadicSet_subset_kcIndexSet m δ s.2⟩)
    refine lintegral_congr fun ω => ?_
    rw [Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hν.le]
  obtain ⟨Y, hYc, -, hYd, hYb⟩ := hC δ hδ ℝ Ω P X hXm A hA hXinc
  have hσ' : ∀ i, σ i ∈ Set.Ioo 0 ((((m + 2 : ℕ) : ℝ) + (τ i - ((m + 2 : ℕ) : ℝ))) *
      (1 - ∑ j, (((m + 2 : ℕ) : ℝ) + (τ j - ((m + 2 : ℕ) : ℝ)))⁻¹) / ν) := by
    intro i
    simp only [he]
    exact hσ i
  have hbound := hYb σ hσ'
  have := countable_kcDyadic_subtype m δ
  have hev : ∀ᵐ ω ∂P, ∀ r : {s : ↥(kolmogorovChentsovIndexSet m δ) // s.1 ∈ kolmogorovChentsovDyadicSet m δ},
      Y r.1 ω = F ω r.1 := by
    rw [ae_all_iff]
    intro r
    exact hYd r.1 r.2
  have hYF : ∀ᵐ ω ∂P, (fun s => Y s ω) = F ω := by
    filter_upwards [hev, hFc] with ω h hc
    exact Continuous.ext_on (dense_kcDyadicSet m δ) (hYc ω) hc (fun s hs => h ⟨s, hs⟩)
  refine le_trans (le_of_eq ?_) hbound
  refine lintegral_congr_ae ?_
  filter_upwards [hYF] with ω h
  have h' : ∀ s, Y s ω = F ω s := fun s => congrFun h s
  have hpow : ∀ x : ℝ≥0∞, x ^ ν = ENNReal.orderIsoRpow ν hν x := fun x => rfl
  rw [hpow]
  simp only [OrderIso.map_iSup, ENNReal.orderIsoRpow_apply, h', Real.dist_eq]
  refine iSup_congr fun r => iSup_congr fun s => iSup_congr fun _ => ?_
  have hden : 0 ≤ ∑ i, |s.1 i - r.1 i| ^ σ i :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hden),
    ENNReal.ofReal_rpow_of_nonneg (div_nonneg (abs_nonneg _) hden) hν.le]

end GreensCDRP

end
