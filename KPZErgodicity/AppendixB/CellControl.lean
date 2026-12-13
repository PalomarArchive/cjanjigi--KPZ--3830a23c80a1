module

public import KPZErgodicity.Frozen.AppendixB.LatticeCast
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import KPZErgodicity.AppendixB.LatticeReduction
public import KPZErgodicity.Frozen.AppendixB.Cell
public import Mathlib.MeasureTheory.Function.LpOrder

/-! Measurable cell majorants, summable lattice tails and uniform cell control in `app:stscc`. -/

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- Counting lattice points in a box bounds the tail-count integrand in `app:stscc`. -/
theorem lattice_tail_count {d : ℕ} (r : ℝ) (hr : 0 ≤ r) :
    (∑' z : Lattice d, if ‖latticeCast z‖ ≤ r then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal ((2 * r + 3) ^ d) := by
  classical
  let m : ℕ := ⌈r⌉₊
  let s : Finset (Lattice d) :=
    Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) m)
  have hmem : ∀ z : Lattice d, ‖latticeCast z‖ ≤ r → z ∈ s := by
    intro z hz
    apply Fintype.mem_piFinset.2
    intro i
    have hi : |(z i : ℝ)| ≤ (m : ℝ) := by
      have hnorm := norm_le_pi_norm (latticeCast z) i
      change |(z i : ℝ)| ≤ ‖latticeCast z‖ at hnorm
      exact hnorm.trans (hz.trans (Nat.le_ceil r))
    have hi' : |z i| ≤ (m : ℤ) := by exact_mod_cast hi
    exact Finset.mem_Icc.2 (abs_le.1 hi')
  have hcard : s.card = (2 * m + 1) ^ d := by
    simp only [s, Fintype.card_piFinset, Int.card_Icc, sub_neg_eq_add,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  calc
    _ ≤ ∑' z : Lattice d, if z ∈ s then (1 : ℝ≥0∞) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro z
      split_ifs with hz hs
      · exact le_rfl
      · exact False.elim (hs (hmem z hz))
      · exact bot_le
      · exact le_rfl
    _ = (s.card : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := s) (fun z hz => ite_eq_right hz)]
      calc
        _ = ∑ _z ∈ s, (1 : ℝ≥0∞) := Finset.sum_congr rfl (fun z hz => ite_eq_left hz)
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ENNReal.ofReal (((2 * m + 1 : ℕ) : ℝ) ^ d) := by
      rw [hcard]
      norm_cast
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ (by positivity)
      have hm : (m : ℝ) < r + 1 := Nat.ceil_lt_add_one hr
      push_cast
      linarith only [hm]

/-- Tonelli and the lattice count turn the cell moment into summable tails in `app:stscc`. -/
theorem lattice_tail_sum
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 0 < d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → ℝ) (hBm : Measurable B) (hB0 : ∀ ω, 0 ≤ B ω)
    (hBi : MemLp B (d : ℝ≥0∞) P)
    (η : ℝ) (hη : 0 < η) :
    (∑' z : Lattice d, P {ω | η * ‖latticeCast z‖ ≤ B ω}) ≠ ∞ := by
  classical
  let G : Ω → ℝ := fun ω => 2 * (B ω / η) + 3
  have hG0 (ω : Ω) : 0 ≤ G ω := by
    dsimp [G]
    exact add_nonneg (mul_nonneg (by norm_num) (div_nonneg (hB0 ω) hη.le)) (by norm_num)
  have hGi : MemLp G (d : ℝ≥0∞) P := by
    convert (hBi.const_mul (2 / η)).add (memLp_const (3 : ℝ)) using 1
    ext ω
    dsimp [G]
    ring
  have hpow : Integrable (fun ω => (G ω) ^ d) P := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hG0 _)] using hGi.integrable_norm_pow (Nat.ne_of_gt hd)
  have hfin : (∫⁻ ω, ENNReal.ofReal ((G ω) ^ d) ∂P) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun ω => pow_nonneg (hG0 ω) d))).1
      hpow.hasFiniteIntegral
  let f : Lattice d → Ω → ℝ≥0∞ := fun z =>
    {ω | η * ‖latticeCast z‖ ≤ B ω}.indicator (fun _ => 1)
  have hset (z : Lattice d) : MeasurableSet {ω | η * ‖latticeCast z‖ ≤ B ω} :=
    measurableSet_le measurable_const hBm
  have hf (z : Lattice d) : Measurable (f z) := measurable_const.indicator (hset z)
  have heq : (∑' z : Lattice d, P {ω | η * ‖latticeCast z‖ ≤ B ω}) =
      ∫⁻ ω, ∑' z : Lattice d, f z ω ∂P := by
    rw [lintegral_tsum (fun z => (hf z).aemeasurable)]
    apply tsum_congr
    intro z
    exact (lintegral_indicator_one (hset z)).symm
  rw [heq]
  apply ne_of_lt
  refine lt_of_le_of_lt (lintegral_mono (fun ω => ?_)) hfin
  have hcount := lattice_tail_count (d := d) (B ω / η) (div_nonneg (hB0 ω) hη.le)
  convert hcount using 1
  apply tsum_congr
  intro z
  dsimp [f, Set.indicator]
  simp only [le_div_iff₀ hη, mul_comm ‖latticeCast z‖ η]

/-- Finitely many exceptional cells at each reciprocal tolerance give uniform
sublinear bounds on every lattice window in `app:stscc`. -/
theorem finite_cell_exceptions_uniform {d : ℕ} (V : Lattice d → ℝ)
    (hfinite : ∀ m : ℕ,
      {z | (1 / (m + 1 : ℝ)) * ‖latticeCast z‖ ≤ V z}.Finite) :
    ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, 0 < n →
        ∀ z : Lattice d, ‖latticeCast z‖ ≤ C * n → V z ≤ ε * n := by
  classical
  intro C hC ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hε hC)
  let η : ℝ := 1 / (m + 1 : ℝ)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηC : η * C < ε := (lt_div_iff₀ hC).1 hm
  let s := (hfinite m).toFinset
  let M : ℝ := ∑ z ∈ s, |V z|
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
  refine ⟨N, fun n hn hn0 z hz => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  by_cases hzs : z ∈ s
  · have hVM : V z ≤ M := by
      exact (le_abs_self _).trans (Finset.single_le_sum (fun w _ => abs_nonneg (V w)) hzs)
    have hMN : M < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).1 hN
      simpa only [mul_comm] using this
    exact hVM.trans (hMN.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hε.le))
  · have hzsmall : V z < η * ‖latticeCast z‖ := by
      have hznot : ¬ η * ‖latticeCast z‖ ≤ V z := by
        simpa only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, η] using hzs
      exact lt_of_not_ge hznot
    calc
      V z ≤ η * ‖latticeCast z‖ := hzsmall.le
      _ ≤ η * (C * n) := mul_le_mul_of_nonneg_left hz hη.le
      _ ≤ ε * n := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hηC.le hnR.le

end KPZErgodicity.AppendixB


namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- Rebasing the supplied cell bound gives a measurable bound with the same
moment order, valid simultaneously on all translated cells in `app:stscc`. -/
theorem rebased_cell_majorant
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : LatticeAction d Ω) (hT : generators_preserve P T)
    (F : Ω → Space d → Space d → ℝ)
    (hF : is_cocycle P F) (hCov : is_shift_covariant P T F)
    (k : Lattice d)
    (hsections : ∀ z,
      MemLp (fun ω => F ω 0 (latticeCast z)) (d : ℝ≥0∞) P)
    (H : Ω → ℝ) (hHm : Measurable H) (hH0 : ∀ ω, 0 ≤ H ω)
    (hHi : MemLp H (d : ℝ≥0∞) P)
    (hbound : ∀ᵐ ω ∂P, ∀ x ∈ cell k, |F ω 0 x| ≤ H ω) :
    ∃ B : Ω → ℝ, Measurable B ∧ (∀ ω, 0 ≤ B ω) ∧
      MemLp B (d : ℝ≥0∞) P ∧
      ∀ᵐ ω ∂P, ∀ z : Lattice d, ∀ x ∈ cell z,
        |F ω (latticeCast z) x| ≤ B (T.shift z ω) := by
  have hpres := measurePreserving_lattice_shift P T hT
  let B : Ω → ℝ := fun ω =>
    H (T.shift (-k) ω) + |F (T.shift (-k) ω) 0 (latticeCast k)|
  have hsection : Measurable (fun ω => F ω 0 (latticeCast k)) :=
    hF.1.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  refine ⟨B, (hHm.comp (T.shift (-k)).measurable).add
    (by simpa only [Real.norm_eq_abs, Function.comp_def] using
      (hsection.comp (T.shift (-k)).measurable).norm),
    fun ω => add_nonneg (hH0 _) (abs_nonneg _), ?_, ?_⟩
  · exact (hHi.comp_measurePreserving (hpres (-k))).add
      (((hsections k).comp_measurePreserving (hpres (-k))).abs)
  obtain ⟨E, hEm, hEP, hE⟩ := hF.2
  obtain ⟨A, hAm, hAP, hA⟩ := hCov
  have hEa : ∀ᵐ ω ∂P, ω ∈ E := (mem_ae_iff_prob_eq_one hEm).2 hEP
  have hAa : ∀ᵐ ω ∂P, ω ∈ A := (mem_ae_iff_prob_eq_one hAm).2 hAP
  -- Countably many translates give one event for the real endpoint identities.
  have hcommon : ∀ᵐ ω ∂P, ∀ v : Lattice d,
      T.shift v ω ∈ E ∧ T.shift v ω ∈ A ∧
        ∀ x ∈ cell k, |F (T.shift v ω) 0 x| ≤ H (T.shift v ω) := by
    apply ae_all_iff.2
    intro v
    exact (hpres v).quasiMeasurePreserving.ae (hEa.and (hAa.and hbound))
  filter_upwards [hcommon] with ω hω
  intro z x hx
  let ξ := T.shift (-k) (T.shift z ω)
  have hξ := hω (-k + z)
  rw [← T.shift_add (-k) z ω] at hξ
  change ξ ∈ E ∧ ξ ∈ A ∧ _ at hξ
  have hωA := (hω 0).2.1
  rw [T.shift_zero] at hωA
  let u : Space d := x - latticeCast z
  have hu : u + latticeCast k ∈ cell k := by
    constructor
    · intro i
      have hi := hx.1 i
      change (k i : ℝ) ≤ x i - (z i : ℝ) + (k i : ℝ)
      change (z i : ℝ) ≤ x i at hi
      linarith only [hi]
    · intro i
      have hi := hx.2 i
      change x i - (z i : ℝ) + (k i : ℝ) ≤ (k i : ℝ) + 1
      change x i ≤ (z i : ℝ) + 1 at hi
      linarith only [hi]
  -- Add the lattice section omitted in the original rebasing argument.
  have htri : |F ξ 0 (u + latticeCast k) - F ξ 0 (latticeCast k)| ≤
      |F ξ 0 (u + latticeCast k)| + |F ξ 0 (latticeCast k)| := by
    simpa only [sub_zero, zero_sub, abs_neg] using
      abs_sub_le (F ξ 0 (u + latticeCast k)) 0 (F ξ 0 (latticeCast k))
  have hc := hE ξ hξ.1 0 (latticeCast k) (u + latticeCast k)
  have hcov := hA ξ hξ.2.1 0 u k
  rw [zero_add] at hcov
  have hcancel : T.shift k ξ = T.shift z ω := by
    dsimp [ξ]
    rw [T.shift_add, add_neg_cancel, T.shift_zero]
  rw [hcancel] at hcov
  have hcovz := hA ω hωA 0 u z
  rw [zero_add, sub_add_cancel] at hcovz
  rw [hcovz]
  change |F (T.shift z ω) 0 u| ≤ H ξ + |F ξ 0 (latticeCast k)|
  rw [← hcov]
  have heq : F ξ (latticeCast k) (u + latticeCast k) =
      F ξ 0 (u + latticeCast k) - F ξ 0 (latticeCast k) := by
    linarith only [hc]
  rw [heq]
  exact htri.trans (add_le_add (hξ.2.2 _ hu) le_rfl)

/-- The rebased cell majorant has uniformly sublinear cell errors on every
lattice window, as required in `app:stscc`, `lm:Bus54`. -/
theorem cell_majorant_sublinear
    {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : LatticeAction d Ω) (hT : generators_preserve P T)
    (F : Ω → Space d → Space d → ℝ)
    (hF : is_cocycle P F) (hCov : is_shift_covariant P T F)
    (k : Lattice d)
    (hsections : ∀ z,
      MemLp (fun ω => F ω 0 (latticeCast z)) (d : ℝ≥0∞) P)
    (H : Ω → ℝ) (hHm : Measurable H) (hH0 : ∀ ω, 0 ≤ H ω)
    (hHi : MemLp H (d : ℝ≥0∞) P)
    (hbound : ∀ᵐ ω ∂P, ∀ x ∈ cell k, |F ω 0 x| ≤ H ω) :
    ∀ᵐ ω ∂P, ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, 0 < n →
        ∀ z : Lattice d, ‖latticeCast z‖ ≤ C * n →
          ∀ x ∈ cell z, |F ω (latticeCast z) x| ≤ ε * n := by
  classical
  -- Rebase the given cell, retaining its lattice section increment.
  obtain ⟨B, hBm, hB0, hBi, hcells⟩ :=
    rebased_cell_majorant P T hT F hF hCov k hsections H hHm hH0 hHi hbound
  have hpres := measurePreserving_lattice_shift P T hT
  -- Stationarity transfers each tail event to the unshifted majorant.
  have hsum (η : ℝ) (hη : 0 < η) :
      (∑' z : Lattice d,
        P {ω | η * ‖latticeCast z‖ ≤ B (T.shift z ω)}) ≠ ∞ := by
    have heq (z : Lattice d) :
        P {ω | η * ‖latticeCast z‖ ≤ B (T.shift z ω)} =
          P {ω | η * ‖latticeCast z‖ ≤ B ω} :=
      (hpres z).measure_preimage_equiv {ω | η * ‖latticeCast z‖ ≤ B ω}
    simp_rw [heq]
    exact lattice_tail_sum hd P B hBm hB0 hBi η hη
  -- Borel–Cantelli is intersected only at countably many reciprocal tolerances.
  have hevents : ∀ᵐ ω ∂P, ∀ m : ℕ,
      {z : Lattice d | (1 / (m + 1 : ℝ)) * ‖latticeCast z‖ ≤
        B (T.shift z ω)}.Finite := by
    apply ae_all_iff.2
    intro m
    exact ae_finite_setOfPred_mem (hsum (1 / (m + 1 : ℝ)) (by positivity))
  filter_upwards [hcells, hevents] with ω hcell hfinite
  -- The finite exceptional cells vanish after division by the radius scale.
  intro C hC ε hε
  obtain ⟨N, hN⟩ := finite_cell_exceptions_uniform
    (fun z => B (T.shift z ω)) hfinite C hC ε hε
  refine ⟨N, fun n hn hn0 z hz x hx => ?_⟩
  exact (hcell z x hx).trans (hN n hn hn0 z hz)

end KPZErgodicity.AppendixB
