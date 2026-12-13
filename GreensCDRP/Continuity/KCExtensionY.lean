module

public import GreensCDRP.Continuity.KCRoundNest
public import PathLaws.KolmogorovChentsov.Modification
public import PathLaws.KolmogorovChentsov.Extension
import GreensCDRP.Continuity.KCDenominator

/-!
# Continuous extension on the Kolmogorov–Chentsov carrier

Construct the continuous process of `thm:KC` from a finite dyadic seminorm moment.
-/

@[expose] public section

namespace GreensCDRP

open PathLaws

open MeasureTheory

/-- From a finite moment of the supremum over `D_δ` at the constant order `c₀`, construct `Y`
with continuous paths, measurable values, a.s. agreement on `D_δ`, and, for every `ω`, either a
constant path or exact agreement with `X` on `D_δ` (`thm:KC`). -/
theorem kc_exists_extension {m : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1)
    {S Ω : Type*} [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S) (hX : ∀ r, Measurable (X r)) {ν c₀ : ℝ} (hν : 0 < ν)
    (hc₀ : 0 < c₀)
    (hfin : ∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovDyadicSet m δ)) (s : ↥(kolmogorovChentsovDyadicSet m δ)) (_ : r ≠ s),
        ENNReal.ofReal (|dist (X s ω) (X r ω) / ∑ i, |s.1 i - r.1 i| ^ c₀| ^ ν)) ∂μ ≠ ⊤) :
    ∃ Y : ↥(kolmogorovChentsovIndexSet m δ) → Ω → S,
      (∀ ω, Continuous fun s => Y s ω) ∧ (∀ s, Measurable (Y s)) ∧
      (∀ s : ↥(kolmogorovChentsovIndexSet m δ), ∀ hs : s.1 ∈ kolmogorovChentsovDyadicSet m δ, ∀ᵐ ω ∂μ, Y s ω = X ⟨s.1, hs⟩ ω) ∧
      ∀ ω, (∀ r s : ↥(kolmogorovChentsovIndexSet m δ), Y r ω = Y s ω) ∨
        ∀ s : ↥(kolmogorovChentsovIndexSet m δ), ∀ hs : s.1 ∈ kolmogorovChentsovDyadicSet m δ, Y s ω = X ⟨s.1, hs⟩ ω := by
  classical
  have := countable_coe_kcDyadicSet m δ
  let Z : Ω → ENNReal := fun ω => ⨆ (r : ↥(kolmogorovChentsovDyadicSet m δ)) (s : ↥(kolmogorovChentsovDyadicSet m δ)) (_ : r ≠ s),
    ENNReal.ofReal (|dist (X s ω) (X r ω) / ∑ i, |s.1 i - r.1 i| ^ c₀| ^ ν)
  -- The finite seminorm defines a measurable event of full measure.
  have hZm : Measurable Z := by
    apply Measurable.iSup; intro r
    apply Measurable.iSup; intro s
    apply Measurable.iSup; intro _
    simpa only [Real.norm_eq_abs] using
      ((((hX s).dist (hX r)).div_const _).norm.pow_const ν).ennreal_ofReal
  let Ω₀ : Set Ω := {ω | Z ω < ⊤}
  have hΩ₀ : MeasurableSet Ω₀ := measurableSet_lt hZm measurable_const
  have hae : ∀ᵐ ω ∂μ, ω ∈ Ω₀ := ae_lt_top hZm hfin
  let D : Set ↥(kolmogorovChentsovIndexSet m δ) := {s | s.1 ∈ kolmogorovChentsovDyadicSet m δ}
  let f : D → Ω → S := fun s => X ⟨s.1.1, s.2⟩
  -- On that event, the dyadic ratio bound gives uniform continuity.
  have huc : ∀ ω ∈ Ω₀, UniformContinuous fun s => f s ω := by
    intro ω hω
    have ht : Z ω ≠ ⊤ := ne_of_lt hω
    apply uniformContinuous_of_dist_le_mul_rpow (K := (Z ω).toReal ^ ν⁻¹ * (m + 2)) hc₀
    intro r s
    let a : ↥(kolmogorovChentsovDyadicSet m δ) := ⟨s.1.1, s.2⟩
    let b : ↥(kolmogorovChentsovDyadicSet m δ) := ⟨r.1.1, r.2⟩
    let d : ℝ := ∑ i, |a.1 i - b.1 i| ^ c₀
    have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
    by_cases hab : a = b
    · have hrs : r = s := Subtype.ext (Subtype.ext (congrArg Subtype.val hab).symm)
      subst s
      simp only [dist_self, Real.zero_rpow hc₀.ne', mul_zero, le_refl]
    have hdpos : 0 < d :=
      kc_denominator_pos (fun h => hab (Subtype.ext h.symm)) (fun _ => c₀)
    have hpow : |dist (X a ω) (X b ω) / d| ^ ν ≤ (Z ω).toReal := by
      apply (ENNReal.ofReal_le_iff_le_toReal ht).mp
      exact le_iSup_of_le b (le_iSup_of_le a (le_iSup_of_le (Ne.symm hab) le_rfl))
    have hratio : dist (X a ω) (X b ω) / d ≤ (Z ω).toReal ^ ν⁻¹ := by
      apply (Real.le_rpow_inv_iff_of_pos (div_nonneg dist_nonneg hd) ENNReal.toReal_nonneg hν).mpr
      simpa only [abs_of_nonneg (div_nonneg dist_nonneg hd)] using hpow
    have hdist := (div_le_iff₀ hdpos).mp hratio
    have hden : d ≤ (m + 2) * dist r s ^ c₀ := by
      calc
        d ≤ ∑ _i : Fin (m + 2), dist r s ^ c₀ := by
          apply Finset.sum_le_sum
          intro i _
          apply Real.rpow_le_rpow (abs_nonneg _) _ hc₀.le
          have hi : |a.1 i - b.1 i| ≤ dist a.1 b.1 := by
            simpa only [Real.dist_eq] using dist_le_pi_dist a.1 b.1 i
          exact hi.trans_eq (show dist a.1 b.1 = dist r s from dist_comm s r)
        _ = _ := by simp
    change dist (X b ω) (X a ω) ≤ _
    rw [dist_comm]
    exact hdist.trans ((mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg ENNReal.toReal_nonneg _)).trans_eq (by ring))
  -- Extend the good paths; use a constant path on the exceptional event.
  obtain ⟨x₀, hx₀⟩ := kcDyadicSet_nonempty hδ
  obtain ⟨Y, hYc, hYm, hYeq, hYoff⟩ := exists_measurable_continuous_extension
    (dense_kcDyadicSet m δ) f (fun s => hX ⟨s.1.1, s.2⟩) hΩ₀ huc
    (X ⟨x₀, hx₀⟩) (hX ⟨x₀, hx₀⟩)
  refine ⟨Y, hYc, hYm, ?_, ?_⟩
  · intro s hs
    filter_upwards [hae] with ω hω
    exact hYeq ⟨s, hs⟩ ω hω
  · intro ω
    by_cases hω : ω ∈ Ω₀
    · exact Or.inr (fun s hs => hYeq ⟨s, hs⟩ ω hω)
    · exact Or.inl (fun r s => (hYoff ω hω r).trans (hYoff ω hω s).symm)

end GreensCDRP

end
