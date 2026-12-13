module

public import GreensCDRP.Continuity.KCSets
public import PathLaws.KolmogorovChentsov.MinkowskiReal
import Mathlib.Tactic

/-!
# KC-08: the degenerate regime `ν < τ_i` for every `i`

Interface of helper item KC-08.
-/

public section

namespace GreensCDRP

open PathLaws

open MeasureTheory

/-- §2.3: if `max ν 1 < τ i` for every `i`, the moment bound forces `X` to be a.s. constant on
`D_δ`. -/
theorem kc_ae_eq_of_degenerate {m : ℕ} {δ : ℝ} {S Ω : Type*} [MetricSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S) (hX : ∀ r, Measurable (X r)) {A ν : ℝ}
    (hν : 0 < ν) (τ : Fin (m + 2) → ℝ) (hτ1 : ∀ i, 1 < τ i) (hτν : ∀ i, ν < τ i)
    (hmom : ∀ r s : ↥(kolmogorovChentsovDyadicSet m δ),
      ∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X r ω) ^ ν) ∂μ ≤
        ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ τ i))
    (r s : ↥(kolmogorovChentsovDyadicSet m δ)) : ∀ᵐ ω ∂μ, X r ω = X s ω := by
  classical
  let ρ : ℝ := max ν 1
  let C : ℝ := max A 0
  have hC : 0 ≤ C := le_max_right _ _
  have hτ : ∀ i, ρ < τ i := fun i => max_lt (hτν i) (hτ1 i)
  have hbound (N : ℕ) :
      ∫⁻ ω, edist (X r ω) (X s ω) ^ ν ∂μ ≤
        ENNReal.ofReal (C * ∑ i, ((2 : ℝ) ^ (ρ - τ i)) ^ N) := by
    let n : ℕ := 2 ^ N
    let p : ℕ → ↥(kolmogorovChentsovDyadicSet m δ) := fun j =>
      ⟨fun i => r.1 i + (min j n : ℕ) / (2 : ℝ) ^ N * (s.1 i - r.1 i),
        segment_mem_kcDyadicSet r.2 s.2 N (min j n) (Nat.min_le_right _ _)⟩
    have hp0 : p 0 = r := by apply Subtype.ext; ext i; simp [p]
    have hpn : p n = s := by
      apply Subtype.ext; ext i
      simp [p, n, Nat.cast_pow, Nat.cast_ofNat]
    have hpinc (j : ℕ) (hj : j ∈ Finset.range n) (i : Fin (m + 2)) :
        |(p (j + 1)).1 i - (p j).1 i| ≤ ((n : ℝ)⁻¹) := by
      have hj' := Finset.mem_range.mp hj
      have heq : (p (j + 1)).1 i - (p j).1 i = (s.1 i - r.1 i) / (n : ℝ) := by
        dsimp [p]
        rw [Nat.min_eq_left (by omega : j + 1 ≤ n), Nat.min_eq_left (by omega : j ≤ n)]
        simp only [Nat.cast_add, Nat.cast_one]
        dsimp [n]
        push_cast
        ring
      rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n)]
      exact (div_le_div_of_nonneg_right
        (abs_sub_le_one_of_mem_kcIndexSet (kcDyadicSet_subset_kcIndexSet m δ s.2)
          (kcDyadicSet_subset_kcIndexSet m δ r.2) i) (by positivity)).trans_eq (one_div _)
    have hM (j : ℕ) (hj : j ∈ Finset.range n) :
        ∫⁻ ω, edist (X (p j) ω) (X (p (j + 1)) ω) ^ ν ∂μ ≤
          ENNReal.ofReal (C * ∑ i, ((n : ℝ)⁻¹) ^ τ i) := by
      simp_rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hν.le]
      rw [show (fun ω => ENNReal.ofReal (dist (X (p j) ω) (X (p (j + 1)) ω) ^ ν)) =
        (fun ω => ENNReal.ofReal (dist (X (p (j + 1)) ω) (X (p j) ω) ^ ν)) by
          funext ω; rw [dist_comm]]
      refine (hmom (p j) (p (j + 1))).trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ C * ∑ i, |(p (j + 1)).1 i - (p j).1 i| ^ τ i :=
          mul_le_mul_of_nonneg_right (le_max_left A 0) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          Real.rpow_le_rpow (abs_nonneg _) (hpinc j hj i) (lt_trans zero_lt_one (hτ1 i)).le) hC
    have hsum := lintegral_rpow_finsetSum_le_card (μ := μ) (Finset.range n)
      (f := fun j ω => edist (X (p j) ω) (X (p (j + 1)) ω))
      (fun j _ => ((hX (p j)).edist (hX (p (j + 1)))).aemeasurable) hν hM
    have hpoly : ∫⁻ ω, edist (X r ω) (X s ω) ^ ν ∂μ ≤
        ∫⁻ ω, (∑ j ∈ Finset.range n, edist (X (p j) ω) (X (p (j + 1)) ω)) ^ ν ∂μ := by
      apply lintegral_mono
      intro ω
      apply ENNReal.rpow_le_rpow _ hν.le
      simpa only [hp0, hpn] using edist_le_range_sum_edist (fun j => X (p j) ω) n
    refine (hpoly.trans hsum).trans_eq ?_
    rw [Finset.card_range]
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) (by positivity : 0 ≤ max ν 1),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    congr 1
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.inv_rpow (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n), ← Real.rpow_add (by positivity : (0 : ℝ) < n)]
    dsimp [n]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast ((2 : ℝ) ^ (ρ - τ i)) N,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hlim : Filter.Tendsto (fun N : ℕ => ENNReal.ofReal (C * ∑ i, ((2 : ℝ) ^ (ρ - τ i)) ^ N))
      Filter.atTop (nhds 0) := by
    have hi (i : Fin (m + 2)) : Filter.Tendsto (fun N : ℕ => ((2 : ℝ) ^ (ρ - τ i)) ^ N)
        Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr (hτ i)))
    simpa only [Function.comp_def, Finset.sum_const_zero, mul_zero, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ (fun i _ => hi i)))
  have hz : ∫⁻ ω, edist (X r ω) (X s ω) ^ ν ∂μ = 0 :=
    le_antisymm (ge_of_tendsto' hlim hbound) zero_le
  have hae := (lintegral_eq_zero_iff (((hX r).edist (hX s)).pow_const ν)).mp hz
  filter_upwards [hae] with ω hω
  exact edist_eq_zero.mp ((ENNReal.rpow_eq_zero_iff_of_pos hν).mp hω)


/-- The constant modification `Y s ω := X x₀ ω`. -/
theorem kc_exists_modification_of_ae_eq {m : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1)
    {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S) (hX : ∀ r, Measurable (X r))
    (hae : ∀ r s : ↥(kolmogorovChentsovDyadicSet m δ), ∀ᵐ ω ∂μ, X r ω = X s ω) :
    ∃ Y : ↥(kolmogorovChentsovIndexSet m δ) → Ω → S, (∀ ω, Continuous fun s => Y s ω) ∧
      (∀ s, Measurable (Y s)) ∧
      (∀ s : ↥(kolmogorovChentsovIndexSet m δ), ∀ hs : s.1 ∈ kolmogorovChentsovDyadicSet m δ, ∀ᵐ ω ∂μ, Y s ω = X ⟨s.1, hs⟩ ω) ∧
      ∀ ω r s, Y r ω = Y s ω := by
  obtain ⟨x₀, hx₀⟩ := kcDyadicSet_nonempty hδ
  let x : ↥(kolmogorovChentsovDyadicSet m δ) := ⟨x₀, hx₀⟩
  exact ⟨fun _ ω => X x ω, fun _ => continuous_const, fun _ => hX x,
    fun s hs => hae x ⟨s.1, hs⟩, fun _ _ _ => rfl⟩


/-- The paper-carrier ratio supremum of a constant path is `0`. -/
theorem kc_iSup_ratio_eq_zero_of_const {m : ℕ} {δ : ℝ} {S : Type*} [MetricSpace S]
    (y : ↥(kolmogorovChentsovIndexSet m δ) → S) (hy : ∀ r s, y r = y s) {ν : ℝ} (hν : 0 < ν)
    (σ : Fin (m + 2) → ℝ) :
    (⨆ (r : ↥(kolmogorovChentsovIndexSet m δ)) (s : ↥(kolmogorovChentsovIndexSet m δ)) (_ : r ≠ s),
      ENNReal.ofReal (|dist (y s) (y r) / (∑ i, |s.1 i - r.1 i| ^ σ i)| ^ ν)) = 0 := by
  apply le_antisymm _ zero_le
  apply iSup_le
  intro r
  apply iSup_le
  intro s
  apply iSup_le
  intro hrs
  simp only [hy s r, dist_self, zero_div, abs_zero, Real.zero_rpow hν.ne', ENNReal.ofReal_zero, le_refl]


end GreensCDRP

end
