module
public import GaussianAnalysis.WhiteNoise.Defs
public import GaussianAnalysis.MultipleIntegral.Defs
import GaussianAnalysis.MultipleIntegral.Elementary

/-!
# Run 080 intake: ga_I2

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.MultipleIntegral.Synthesis`.

Origin: Run 078 (drafting), audited in Run 080 (group GA-I); calibration written in the audit
-/

public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

theorem exists_bounded_offDiagonal_synthesis {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T)
    (P : Measure Ω)
    (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsWhiteNoise μ P W)
    (k n : ℕ) (c : Fin n → ℝ) (A : Fin n → Fin k → Set T)
    (hA : ∀ r i, MeasurableSet (A r i))
    (hAf : ∀ r i, μ (A r i) ≠ ∞)
    (hd : ∀ r, Pairwise (Function.onFun Disjoint (A r)))
    (g : Fin n → Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)))
    (hg : ∀ r, (g r : (Fin k → T) → ℝ) =ᵐ[Measure.pi (fun _ : Fin k => μ)]
      (Set.univ.pi (A r)).indicator (fun _ => (1 : ℝ))) :
    ∃ Y : Lp ℝ 2 P,
      (Y : Ω → ℝ) =ᵐ[P] (fun ω => ∑ r, c r *
        ∏ i, W (indicatorConstLp 2 (hA r i) (hAf r i) (1 : ℝ)) ω) ∧
      ‖Y‖ ≤ Real.sqrt (Nat.factorial k) * ‖∑ r, c r • g r‖ := by
  classical
  -- Step 1: the product measure of a box with finite-measure sides is the product of the
  -- side measures; no σ-finiteness of `μ` is needed.
  have hbox : ∀ C : Fin k → Set T, (∀ i, MeasurableSet (C i)) → (∀ i, μ (C i) ≠ ∞) →
      Measure.pi (fun _ : Fin k => μ) (Set.univ.pi C) = ∏ i, μ (C i) := by
    intro C hC hCf
    have hmeas : MeasurableSet (Set.univ.pi C) := MeasurableSet.univ_pi hC
    refine le_antisymm ?_ ?_
    · rw [Measure.pi_def, toMeasure_apply _ _ hmeas]
      exact OuterMeasure.pi_pi_le _ _
    · have : ∀ i, IsFiniteMeasure (μ.restrict (C i)) :=
        fun i => isFiniteMeasure_restrict.mpr (hCf i)
      have h1 : Measure.pi (fun i => μ.restrict (C i)) (Set.univ.pi C) = ∏ i, μ (C i) := by
        rw [Measure.pi_pi]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Measure.restrict_apply (hC i), Set.inter_self]
      rw [← h1, Measure.pi_def, Measure.pi_def, toMeasure_apply _ _ hmeas,
        toMeasure_apply _ _ hmeas]
      refine (OuterMeasure.le_pi.mpr fun s _ => ?_) _
      refine (OuterMeasure.pi_pi_le _ s).trans (Finset.prod_le_prod fun i _ => ?_)
      exact Measure.le_iff'.mp Measure.restrict_le_self (s i)
  -- Step 2: inner products of two box indicators in `L²(μ^k)`.
  have hip : ∀ (C C' : Fin k → Set T), (∀ i, MeasurableSet (C i)) →
      (∀ i, MeasurableSet (C' i)) → (∀ i, μ (C i) ≠ ∞) →
      ∀ u v : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)),
      (u : (Fin k → T) → ℝ) =ᵐ[Measure.pi (fun _ : Fin k => μ)]
        (Set.univ.pi C).indicator (fun _ => (1 : ℝ)) →
      (v : (Fin k → T) → ℝ) =ᵐ[Measure.pi (fun _ : Fin k => μ)]
        (Set.univ.pi C').indicator (fun _ => (1 : ℝ)) →
      inner ℝ u v = ∏ i, μ.real (C i ∩ C' i) := by
    intro C C' hC hC' hCf u v hu hv
    have hmeas : MeasurableSet (Set.univ.pi fun i => C i ∩ C' i) :=
      MeasurableSet.univ_pi fun i => (hC i).inter (hC' i)
    rw [MeasureTheory.L2.inner_def]
    have hpt : (fun a => inner ℝ (u a) (v a)) =ᵐ[Measure.pi (fun _ : Fin k => μ)]
        (Set.univ.pi fun i => C i ∩ C' i).indicator 1 := by
      filter_upwards [hu, hv] with a ha hb
      rw [ha, hb, Set.pi_inter_distrib]
      by_cases h1 : a ∈ Set.univ.pi C <;> by_cases h2 : a ∈ Set.univ.pi C' <;>
        simp [h1, h2]
    rw [integral_congr_ae hpt, integral_indicator_one hmeas, measureReal_def,
      hbox _ (fun i => (hC i).inter (hC' i))
        (fun i => (measure_mono Set.inter_subset_left).trans_lt (hCf i).lt_top |>.ne),
      ENNReal.toReal_prod]
    rfl
  -- Step 3: the elementary products are in `L²(P)`, with the permanent cross moments.
  have hX : ∀ r, ∃ X : Lp ℝ 2 P, (X : Ω → ℝ) =ᵐ[P]
      fun ω => ∏ i, W (indicatorConstLp 2 (hA r i) (hAf r i) (1 : ℝ)) ω := by
    intro r
    obtain ⟨X, -, hX, -, -⟩ := exists_offDiagonal_product_cross_inner μ P W hW k (A r) (A r)
      (hA r) (hA r) (hAf r) (hAf r) (hd r) (hd r)
    exact ⟨X, hX⟩
  choose X hXae using hX
  have hXX : ∀ r s, inner ℝ (X r) (X s) =
      ∑ σ : Equiv.Perm (Fin k), ∏ i, μ.real (A r i ∩ A s (σ i)) := by
    intro r s
    obtain ⟨X', Y', hX', hY', hin⟩ := exists_offDiagonal_product_cross_inner μ P W hW k
      (A r) (A s) (hA r) (hA s) (hAf r) (hAf s) (hd r) (hd s)
    have e1 : X' = X r := Lp.ext (hX'.trans (hXae r).symm)
    have e2 : Y' = X s := Lp.ext (hY'.trans (hXae s).symm)
    rw [← e1, ← e2, hin]
  -- Step 4: the stochastic synthesis.
  refine ⟨∑ r, c r • X r, ?_, ?_⟩
  · have hall : ∀ᵐ ω ∂P, ∀ r, (X r : Ω → ℝ) ω =
        ∏ i, W (indicatorConstLp 2 (hA r i) (hAf r i) (1 : ℝ)) ω :=
      ae_all_iff.mpr hXae
    filter_upwards [Lp.coeFn_finsetSum (Finset.univ : Finset (Fin n)) (fun r => c r • X r),
      hall, ae_all_iff.mpr fun r => Lp.coeFn_smul (c r) (X r)] with ω h1 h2 h3
    rw [h1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [h3 r, Pi.smul_apply, smul_eq_mul, h2 r]
  · -- Step 5: the k! bound.
    set F : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) := ∑ r, c r • g r with hF
    have hside : ∀ r i, μ (A r i) ≠ ∞ := hAf
    -- permuted boxes, realized as indicators in `L²(μ^k)`
    have hboxfin : ∀ (σ : Equiv.Perm (Fin k)) s,
        Measure.pi (fun _ : Fin k => μ) (Set.univ.pi fun i => A s (σ i)) ≠ ∞ := by
      intro σ s
      rw [hbox _ (fun i => hA s (σ i)) (fun i => hside s (σ i))]
      exact ENNReal.prod_ne_top fun i _ => hside s (σ i)
    let gσ : Equiv.Perm (Fin k) → Fin n → Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) :=
      fun σ s => indicatorConstLp 2 (MeasurableSet.univ_pi fun i => hA s (σ i))
        (hboxfin σ s) (1 : ℝ)
    let G : Equiv.Perm (Fin k) → Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) :=
      fun σ => ∑ s, c s • gσ σ s
    let M : Equiv.Perm (Fin k) → ℝ := fun σ =>
      ∑ r, ∑ s, c r * c s * ∏ i, μ.real (A r i ∩ A s (σ i))
    have hFF : ‖F‖ ^ 2 = M 1 := by
      rw [← real_inner_self_eq_norm_sq, hF, sum_inner]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right,
        hip (A r) (A s) (hA r) (hA s) (hAf r) (g r) (g s) (hg r) (hg s)]
      simp only [Equiv.Perm.coe_one, id_eq]
      ring
    have hFG : ∀ σ, inner ℝ F (G σ) = M σ := by
      intro σ
      rw [hF, sum_inner]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right,
        hip (A r) (fun i => A s (σ i)) (hA r) (fun i => hA s (σ i)) (hAf r) (g r) (gσ σ s)
          (hg r) indicatorConstLp_coeFn]
      ring
    have hGG : ∀ σ, ‖G σ‖ ^ 2 = M 1 := by
      intro σ
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right,
        hip (fun i => A r (σ i)) (fun i => A s (σ i)) (fun i => hA r (σ i))
          (fun i => hA s (σ i)) (fun i => hAf r (σ i)) (gσ σ r) (gσ σ s)
          indicatorConstLp_coeFn indicatorConstLp_coeFn]
      rw [Equiv.prod_comp σ (fun i => μ.real (A r i ∩ A s i))]
      simp only [Equiv.Perm.coe_one, id_eq]
      ring
    have hMσ : ∀ σ, M σ ≤ ‖F‖ ^ 2 := by
      intro σ
      rw [← hFG σ]
      calc inner ℝ F (G σ) ≤ ‖F‖ * ‖G σ‖ := real_inner_le_norm _ _
        _ = ‖F‖ ^ 2 := by
          have h1 : ‖G σ‖ = ‖F‖ := by
            have := hGG σ
            rw [← hFF] at this
            exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
          rw [h1, sq]
    have hYY0 : ‖∑ r, c r • X r‖ ^ 2 =
        ∑ r, ∑ s, c r * c s * inner ℝ (X r) (X s) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    have hYY : ‖∑ r, c r • X r‖ ^ 2 = ∑ σ : Equiv.Perm (Fin k), M σ := by
      rw [hYY0]
      simp only [hXX, M, Finset.mul_sum]
      calc ∑ r, ∑ s, ∑ σ : Equiv.Perm (Fin k), c r * c s * ∏ i, μ.real (A r i ∩ A s (σ i))
          = ∑ r, ∑ σ : Equiv.Perm (Fin k), ∑ s, c r * c s * ∏ i, μ.real (A r i ∩ A s (σ i)) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    have hsq : ‖∑ r, c r • X r‖ ^ 2 ≤ (Nat.factorial k : ℝ) * ‖F‖ ^ 2 := by
      rw [hYY]
      calc ∑ σ : Equiv.Perm (Fin k), M σ ≤ ∑ _σ : Equiv.Perm (Fin k), ‖F‖ ^ 2 :=
            Finset.sum_le_sum fun σ _ => hMσ σ
        _ = (Nat.factorial k : ℝ) * ‖F‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
    rw [← Real.sqrt_sq (norm_nonneg (∑ r, c r • X r))]
    calc Real.sqrt (‖∑ r, c r • X r‖ ^ 2) ≤ Real.sqrt ((Nat.factorial k : ℝ) * ‖F‖ ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (Nat.factorial k) * ‖F‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

end GaussianAnalysis
end
