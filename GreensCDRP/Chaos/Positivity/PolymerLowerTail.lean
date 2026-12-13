module

public import GreensCDRP.Chaos.Positivity.PolymerObjects
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Exp

import GreensCDRP.Chaos.Positivity.PolymerCells
import GreensCDRP.Chaos.Positivity.PolymerMoments
import GreensCDRP.Chaos.Positivity.PolymerOverlap
import GreensCDRP.Chaos.Positivity.PolymerBridges
import GreensCDRP.Chaos.Positivity.OverlapParameter
import GreensCDRP.External.Provider.WhiteNoiseExists
import RandomWalk.Counting
import GaussianAnalysis.Concentration.LogSumExp
import GaussianAnalysis.Concentration.HasLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# Run 093 intake: pos_T2

Polymer partitions admit uniform good-set estimates and Gaussian lower-tail bounds.

Origin: Run 090 (drafting), audited in Run 093 (group IPDb)
-/

open MeasureTheory RandomWalk Filter Topology
open scoped BigOperators ENNReal

public section

namespace GreensCDRP

/-- The coordinate vector of a bridge: one unit vector per visited site. -/
private noncomputable def bridgeVec (n : ℕ)
    (e : Fin (polymerIndices n).card ≃ ↥(polymerIndices n))
    (b : Fin (polymerLength n) → Bool) : EuclideanSpace ℝ (Fin (polymerIndices n).card) :=
  ∑ i ∈ Finset.Icc 1 (polymerLength n),
    if h : (i, walkPosition b i) ∈ polymerIndices n then
      EuclideanSpace.single (e.symm ⟨(i, walkPosition b i), h⟩) (1 : ℝ) else 0

private lemma inner_bridgeVec (n : ℕ)
    (e : Fin (polymerIndices n).card ≃ ↥(polymerIndices n))
    (b : Fin (polymerLength n) → Bool) (g : EuclideanSpace ℝ (Fin (polymerIndices n).card)) :
    inner ℝ (bridgeVec n e b) g = ∑ i ∈ Finset.Icc 1 (polymerLength n),
      (if hj : (i, walkPosition b i) ∈ polymerIndices n then
        g (e.symm ⟨(i, walkPosition b i), hj⟩) else 0) := by
  simp only [bridgeVec, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [EuclideanSpace.inner_single_left]; simp
  · simp

private lemma bridgeVec_apply (n : ℕ)
    (e : Fin (polymerIndices n).card ≃ ↥(polymerIndices n))
    (b : Fin (polymerLength n) → Bool) (k : ↥(polymerIndices n)) :
    bridgeVec n e b (e.symm k) =
      ∑ i ∈ Finset.Icc 1 (polymerLength n),
        (if ((i, walkPosition b i) : ℕ × ℤ) = k.val then (1 : ℝ) else 0) := by
  simp only [bridgeVec, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (i, walkPosition b i) ∈ polymerIndices n
  · simp only [h, ↓reduceDIte, PiLp.single_apply]
    simp only [e.symm.injective.eq_iff, Subtype.ext_iff]
    exact if_congr eq_comm rfl rfl
  · simp only [h, ↓reduceDIte]
    have hne : ((i, walkPosition b i) : ℕ × ℤ) ≠ k.val := fun heq => h (heq ▸ k.2)
    simp [hne]

private lemma inner_bridgeVec_bridgeVec (n : ℕ)
    (e : Fin (polymerIndices n).card ≃ ↥(polymerIndices n))
    {b b' : Fin (polymerLength n) → Bool} (hb : b ∈ walkBridges (polymerLength n))
    (hb' : b' ∈ walkBridges (polymerLength n)) :
    inner ℝ (bridgeVec n e b) (bridgeVec n e b') = (polymerOverlap n b b' : ℝ) := by
  rw [inner_bridgeVec]
  have hterm : ∀ i ∈ Finset.Icc 1 (polymerLength n),
      (if hj : (i, walkPosition b i) ∈ polymerIndices n then
        bridgeVec n e b' (e.symm ⟨(i, walkPosition b i), hj⟩) else 0) =
      if walkPosition b i = walkPosition b' i then (1 : ℝ) else 0 := by
    intro i hi
    obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
    have hmem := mem_polymerIndices_of_mem_walkBridges hb hi1 hiN
    simp only [hmem, ↓reduceDIte]
    rw [bridgeVec_apply]
    simp only [Prod.mk.injEq]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hp : walkPosition b i = walkPosition b' i
    · rw [ite_eq_left hp]
      have : (Finset.Icc 1 (polymerLength n)).filter
          (fun i' => i' = i ∧ walkPosition b' i' = walkPosition b i) = {i} := by
        ext i'
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · exact fun h => h.2.1
        · rintro rfl; exact ⟨⟨hi1, hiN⟩, rfl, hp.symm⟩
      rw [this, Finset.card_singleton, Nat.cast_one]
    · rw [ite_eq_right hp]
      have : (Finset.Icc 1 (polymerLength n)).filter
          (fun i' => i' = i ∧ walkPosition b' i' = walkPosition b i) = ∅ := by
        ext i'
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro - rfl h
        exact hp h.symm
      rw [this, Finset.card_empty, Nat.cast_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, polymerOverlap, polymerInteriorOverlap]
  have hN : 1 ≤ polymerLength n := by unfold polymerLength; omega
  have hIcc : Finset.Icc 1 (polymerLength n) =
      insert (polymerLength n) (Finset.Icc 1 (polymerLength n - 1)) := by
    have := Finset.insert_Icc_right_eq_Icc_add_one (a := 1) (b := polymerLength n - 1)
      (by omega)
    rw [Nat.sub_add_cancel hN] at this
    exact this.symm
  have hend : walkPosition b (polymerLength n) = walkPosition b' (polymerLength n) := by
    have h1 : walkPosition b (polymerLength n) = 0 := by simpa [walkBridges] using hb
    have h2 : walkPosition b' (polymerLength n) = 0 := by simpa [walkBridges] using hb'
    rw [h1, h2]
  have hnot : polymerLength n ∉ Finset.Icc 1 (polymerLength n - 1) := by
    simp only [Finset.mem_Icc, not_and, not_le]; omega
  rw [hIcc, Finset.filter_insert]
  simp only [hend, ↓reduceIte]
  rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_filter, not_and]; exact fun h => absurd h hnot)]

/-- The squared microscopic coupling. -/
private lemma polymerCoupling_sq (n : ℕ) (τ β : ℝ) (hτ : 0 < τ) :
    polymerCoupling n τ β ^ 2 = β ^ 2 * Real.sqrt τ / 2 / Real.sqrt (polymerLength n : ℝ) := by
  have hN : (0 : ℝ) < (polymerLength n : ℝ) := by unfold polymerLength; positivity
  have hε : 0 ≤ polymerMesh n τ := div_nonneg hτ.le hN.le
  have h4 : (polymerMesh n τ ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (polymerMesh n τ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε, Real.sqrt_eq_rpow]
    norm_num
  rw [polymerCoupling, div_pow, mul_pow, h4, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    polymerMesh, Real.sqrt_div' _ hN.le]
  field_simp

/-- Common good-set constants selected before n, duration, coupling and Gaussian dimension.
The coordinate adapter is a theorem-local expression on the adopted site set. -/
theorem polymerPartition_good_set :
    ∀ B T : ℝ, 0 < B → 0 < T →
      ∃ Q c D : ℝ, 0 < Q ∧ c ∈ Set.Ioc 0 1 ∧ 0 < D ∧
      ∀ (n : ℕ) (τ β : ℝ), 0 < τ → τ ≤ T → |β| ≤ B →
      ∀ e : Fin (polymerIndices n).card ≃ ↥(polymerIndices n),
      let l := polymerCoupling n τ β
      let G := fun (g : EuclideanSpace ℝ (Fin (polymerIndices n).card)) (j : ℕ × ℤ) =>
        if hj : j ∈ polymerIndices n then g (e.symm ⟨j, hj⟩) else 0
      let R := fun g => polymerPartition n l (G g)
      let H := fun g => polymerOverlapPartition n l (G g)
      let A := {g | 1 / 2 ≤ R g ∧ H g / R g ^ 2 ≤ Q * Real.sqrt (polymerLength n : ℝ)}
      MeasurableSet A ∧
      ENNReal.ofReal c ≤
        ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (polymerIndices n).card)) A ∧
      ∀ g ∈ A, ‖gradient (fun x => Real.log (R x)) g‖ ≤ D := by
  intro B T _ _
  obtain ⟨_, M, _, hM, hMbd⟩ := polymerOverlap_exponential_bounds
  set A0 : ℝ := 1 + B ^ 2 * Real.sqrt T / 2 with hA0def
  have hA0 : 0 < A0 := by positivity
  set L : ℝ := M A0 with hLdef
  have hL1 : 1 ≤ L := (hM A0 hA0).2.2
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  set J : ℝ := M (2 * A0) / A0 with hJdef
  have hJ : 0 < J := div_pos (lt_of_lt_of_le one_pos (hM (2 * A0) (by positivity)).2.2) hA0
  set Qc : ℝ := 32 * L * J with hQdef
  have hQ : 0 < Qc := by positivity
  refine ⟨Qc, 1 / (8 * L), Real.sqrt (A0 * Qc), hQ, ⟨by positivity, ?_⟩,
    Real.sqrt_pos.2 (by positivity), ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  intro n τ β hτ hτT hβ e l G R H A
  set s : ℝ := Real.sqrt (polymerLength n : ℝ) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 (by unfold polymerLength; positivity)
  set astar : ℝ := β ^ 2 * Real.sqrt τ / 2 with hastar
  have hCA := overlap_parameter_le B T τ β hτT hβ
  have hl2 : l ^ 2 = astar / s := polymerCoupling_sq n τ β hτ
  have hexpo : ∀ b b' : Fin (polymerLength n) → Bool,
      l ^ 2 * (polymerOverlap n b b' : ℝ) ≤ A0 * (polymerOverlap n b b' : ℝ) / s := by
    intro b b'
    rw [hl2, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hs0.le
    exact mul_le_mul_of_nonneg_right hCA.2 (Nat.cast_nonneg _)
  -- the log-sum-exp form
  have hbr : (walkBridges (polymerLength n)).Nonempty :=
    walkBridges_nonempty (even_polymerLength n)
  set v := bridgeVec n e with hvdef
  set c0 : ℝ := (polymerLength n : ℝ) * l ^ 2 / 2 with hc0
  have hwG : ∀ g b, polymerExponentialWeight n l (G g) b =
      Real.exp (l * inner ℝ (v b) g - c0) := by
    intro g b
    rw [hvdef, inner_bridgeVec]
    rfl
  have hR : R = fun g => 𝔼 b ∈ walkBridges (polymerLength n),
      Real.exp (l * inner ℝ (v b) g - c0) := by
    funext g
    exact Finset.expect_congr rfl fun b _ => hwG g b
  have hH : H = fun g => 𝔼 b ∈ walkBridges (polymerLength n),
      𝔼 b' ∈ walkBridges (polymerLength n), inner ℝ (v b) (v b') *
        Real.exp (l * inner ℝ (v b) g - c0) * Real.exp (l * inner ℝ (v b') g - c0) := by
    funext g
    refine Finset.expect_congr rfl fun b hb => Finset.expect_congr rfl fun b' hb' => ?_
    rw [hvdef, inner_bridgeVec_bridgeVec n e hb hb', ← hvdef, hwG, hwG]
  obtain ⟨hpos, hsmooth, -, hgrad⟩ :=
    GaussianAnalysis.logSumExp_pos_contDiff_convexOn_norm_gradient_sq
      (walkBridges (polymerLength n)) hbr v l c0
  have hRcont : Continuous R := by rw [hR]; exact hsmooth.continuous
  have hHcont : Continuous H := by
    rw [hH]
    simp only [Finset.expect_eq_sum_div_card]
    refine Continuous.div_const (continuous_finsetSum _ fun b _ => ?_) _
    refine Continuous.div_const (continuous_finsetSum _ fun b' _ => ?_) _
    fun_prop
  have hgrad' : ∀ g, ‖gradient (fun x => Real.log (R x)) g‖ ^ 2 = l ^ 2 * H g / R g ^ 2 := by
    intro g; rw [hR, hH]; exact hgrad g
  have hAm : MeasurableSet A :=
    (measurableSet_le measurable_const hRcont.measurable).inter
      (measurableSet_le ((hHcont.measurable).div (hRcont.measurable.pow_const 2))
        measurable_const)
  refine ⟨hAm, ?_, ?_⟩
  · -- the mass of the good set, through one white noise (pos_F2 and pos_F3)
    obtain ⟨Ω, mΩ, P, W, hPP, hW⟩ := GreensCDRP.Provider.exists_isWhiteNoise.{0}
    obtain ⟨-, hXlaw⟩ := hasLaw_polymerCellLp Ω P W hW n τ hτ e
    set X : Ω → EuclideanSpace ℝ (Fin (polymerIndices n).card) := fun ω =>
      WithLp.toLp 2 (fun m => W (polymerCellLp n τ (e m).val) ω) with hX
    set Gw : Ω → (ℕ × ℤ) → ℝ := fun ω j => W (polymerCellLp n τ j) ω with hGw
    have hwX : ∀ ω, ∀ b ∈ walkBridges (polymerLength n),
        polymerExponentialWeight n l (G (X ω)) b = polymerExponentialWeight n l (Gw ω) b := by
      intro ω b hb
      have hsum : ∑ i ∈ Finset.Icc 1 (polymerLength n), G (X ω) (i, walkPosition b i) =
          ∑ i ∈ Finset.Icc 1 (polymerLength n), Gw ω (i, walkPosition b i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
        have hmem := mem_polymerIndices_of_mem_walkBridges hb hi1 hiN
        simp only [G, hmem, ↓reduceDIte, hX, hGw, Equiv.apply_symm_apply]
      simp only [polymerExponentialWeight]
      rw [hsum]
    have hRX : ∀ ω, R (X ω) = polymerPartition n l (Gw ω) := fun ω =>
      Finset.expect_congr rfl fun b hb => hwX ω b hb
    have hHX : ∀ ω, H (X ω) = polymerOverlapPartition n l (Gw ω) := fun ω =>
      Finset.expect_congr rfl fun b hb => Finset.expect_congr rfl fun b' hb' => by
        rw [hwX ω b hb, hwX ω b' hb']
    obtain ⟨-, ⟨hR1i, hR1⟩, ⟨hR2i, hR2⟩, ⟨hHi, hHv⟩, -⟩ :=
      polymerPartition_moments Ω P W hW n τ l hτ
    obtain ⟨hRm, -, -, hHm⟩ := measurable_polymerPartitions Ω P W hW n τ l
    set RΩ : Ω → ℝ := fun ω => polymerPartition n l (Gw ω) with hRΩ
    set HΩ : Ω → ℝ := fun ω => polymerOverlapPartition n l (Gw ω) with hHΩ
    have hRm' : Measurable RΩ := hRm
    have hHm' : Measurable HΩ := hHm
    have hR1i' : Integrable RΩ P := hR1i
    have hR1' : ∫ ω, RΩ ω ∂P = 1 := hR1
    have hR2i' : Integrable (fun ω => RΩ ω ^ 2) P := hR2i
    have hHi' : Integrable HΩ P := hHi
    have hER2 : ∫ ω, RΩ ω ^ 2 ∂P ≤ L := by
      rw [show ∫ ω, RΩ ω ^ 2 ∂P = _ from hR2]
      refine le_trans (Finset.expect_le_expect fun b _ => Finset.expect_le_expect fun b' _ =>
        Real.exp_le_exp.mpr (hexpo b b')) (hMbd A0 hA0 n).1
    have hEH : ∫ ω, HΩ ω ∂P ≤ J * s := by
      rw [show ∫ ω, HΩ ω ∂P = _ from hHv]
      refine le_trans (Finset.expect_le_expect fun b _ => Finset.expect_le_expect fun b' _ =>
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hexpo b b')) (Nat.cast_nonneg _))
        ?_
      refine le_trans (hMbd A0 hA0 n).2 (le_of_eq ?_)
      rw [hJdef]; ring
    have hHnn : ∀ ω, 0 ≤ HΩ ω := fun ω =>
      Finset.expect_nonneg fun b _ => Finset.expect_nonneg fun b' _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
    -- Paley–Zygmund through a pointwise bound
    set S1 : Set Ω := {ω | 1 / 2 ≤ RΩ ω} with hS1
    have hS1m : MeasurableSet S1 := measurableSet_le measurable_const hRm'
    have hpt : ∀ ω, RΩ ω ≤ 1 / 2 + RΩ ω ^ 2 / (4 * L) + L * S1.indicator 1 ω := by
      intro ω
      have hq : 0 ≤ RΩ ω ^ 2 / (4 * L) := by positivity
      by_cases h : 1 / 2 ≤ RΩ ω
      · rw [Set.indicator_of_mem (show ω ∈ S1 from h), Pi.one_apply, mul_one]
        have : RΩ ω ≤ RΩ ω ^ 2 / (4 * L) + L := by
          rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (RΩ ω - 2 * L)]
        linarith
      · rw [Set.indicator_of_notMem (show ω ∉ S1 from h)]
        push Not at h
        simp only [mul_zero, add_zero]
        linarith
    have hind : Integrable (S1.indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hS1m
    have hi3 : Integrable (fun ω => RΩ ω ^ 2 / (4 * L)) P := hR2i'.div_const _
    have hi1 : Integrable (fun ω => 1 / 2 + RΩ ω ^ 2 / (4 * L)) P :=
      (integrable_const _).add hi3
    have hi2 : Integrable (fun ω => L * S1.indicator 1 ω) P := hind.const_mul _
    have hrhs : Integrable (fun ω => 1 / 2 + RΩ ω ^ 2 / (4 * L) + L * S1.indicator 1 ω) P :=
      hi1.add hi2
    have hPZ : 1 / (4 * L) ≤ P.real S1 := by
      have h1 := integral_mono hR1i' hrhs hpt
      rw [hR1', integral_add hi1 hi2, integral_add (integrable_const _) hi3, integral_const,
        integral_div, integral_const_mul, integral_indicator_one hS1m] at h1
      simp only [probReal_univ, smul_eq_mul, one_mul] at h1
      have h2 : (∫ ω, RΩ ω ^ 2 ∂P) / (4 * L) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    -- Markov on the overlap partition function
    set t : ℝ := Qc * s / 4 with htdef
    have ht0 : 0 < t := by positivity
    set T1 : Set Ω := {ω | t ≤ HΩ ω} with hT1
    have hMk : P.real T1 ≤ 1 / (8 * L) := by
      have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hHnn) hHi' t
      have h2 : t * P.real T1 ≤ J * s := le_trans h1 hEH
      rw [le_div_iff₀ (by positivity)]
      have h3 : t = 8 * L * (J * s) := by rw [htdef, hQdef]; ring
      rw [h3] at h2
      have hJs : 0 < J * s := by positivity
      nlinarith
    -- the good event is inside the good set
    have hsub : S1 \ T1 ⊆ {ω | X ω ∈ A} := by
      rintro ω ⟨h1, h2⟩
      simp only [hS1, hT1, Set.mem_ofPred_eq, not_le] at h1 h2
      show 1 / 2 ≤ R (X ω) ∧ H (X ω) / R (X ω) ^ 2 ≤ Qc * s
      rw [hRX, hHX]
      refine ⟨h1, ?_⟩
      have hRq : 1 / 4 ≤ RΩ ω ^ 2 := by
        calc (1 : ℝ) / 4 = (1 / 2) ^ 2 := by norm_num
          _ ≤ RΩ ω ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hRq)]
      calc HΩ ω ≤ t := h2.le
        _ = Qc * s * (1 / 4) := by rw [htdef]; ring
        _ ≤ Qc * s * RΩ ω ^ 2 := mul_le_mul_of_nonneg_left hRq (by positivity)
    have hdiff : P.real S1 ≤ P.real (S1 \ T1) + P.real T1 := by
      calc P.real S1 ≤ P.real ((S1 \ T1) ∪ T1) :=
            measureReal_mono (by rw [Set.sdiff_union_self]; exact Set.subset_union_left)
        _ ≤ P.real (S1 \ T1) + P.real T1 := measureReal_union_le _ _
    have hgood : 1 / (8 * L) ≤ P.real {ω | X ω ∈ A} := by
      have h8 : 1 / (8 * L) = 1 / (4 * L) - 1 / (8 * L) := by field_simp; ring
      calc 1 / (8 * L) = 1 / (4 * L) - 1 / (8 * L) := h8
        _ ≤ P.real S1 - P.real T1 := by linarith
        _ ≤ P.real (S1 \ T1) := by linarith
        _ ≤ P.real {ω | X ω ∈ A} := measureReal_mono hsub
    have hmeq := hXlaw.measure_eq (p := fun x => x ∈ A) hAm
    rw [Set.ofPred_mem_eq] at hmeq
    rw [← hmeq, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hgood
  · -- the gradient bound on the good set
    intro g hg
    have hle : ‖gradient (fun x => Real.log (R x)) g‖ ^ 2 ≤ A0 * Qc := by
      rw [hgrad' g, mul_div_assoc]
      calc l ^ 2 * (H g / R g ^ 2) ≤ l ^ 2 * (Qc * s) :=
            mul_le_mul_of_nonneg_left hg.2 (sq_nonneg _)
        _ = astar * Qc := by rw [hl2]; field_simp
        _ ≤ A0 * Qc := mul_le_mul_of_nonneg_right hCA.2 hQ.le
    exact Real.le_sqrt_of_sq_le hle

/-- Uniform finite lower tail, with the exact Gaussian exponent and microscopic coupling. -/
theorem polymerPartition_lower_tail :
    ∀ B T : ℝ, 0 < B → 0 < T → ∃ a b : ℝ, a ∈ Set.Ioc 0 1 ∧ 0 < b ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
      IsWhiteNoise P W →
      ∀ (n : ℕ) (τ β : ℝ), 0 < τ → τ ≤ T → |β| ≤ B → ∀ z : ℝ, 0 < z →
        P {ω | polymerPartition n (polymerCoupling n τ β)
            (fun j => W (polymerCellLp n τ j) ω) < a * Real.exp (-b * z)} ≤
          ENNReal.ofReal (Real.exp (-(z ^ 2) / 2)) := by
  intro B T hB hT
  obtain ⟨Q, c, D, _, hc, hD, hgood⟩ := polymerPartition_good_set B T hB hT
  set r : ℝ := Real.sqrt (2 * Real.log (1 / c)) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨1 / 2 * Real.exp (-D * r), D, ⟨by positivity, ?_⟩, hD, ?_⟩
  · have : Real.exp (-D * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  intro Ω _ P W hW n τ β hτ hτT hβ z hz
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  let e : Fin (polymerIndices n).card ≃ ↥(polymerIndices n) := (polymerIndices n).equivFin.symm
  let l := polymerCoupling n τ β
  let G : EuclideanSpace ℝ (Fin (polymerIndices n).card) → (ℕ × ℤ) → ℝ := fun g j =>
    if hj : j ∈ polymerIndices n then g (e.symm ⟨j, hj⟩) else 0
  let R : EuclideanSpace ℝ (Fin (polymerIndices n).card) → ℝ := fun g =>
    polymerPartition n l (G g)
  let A : Set (EuclideanSpace ℝ (Fin (polymerIndices n).card)) :=
    {g | 1 / 2 ≤ R g ∧
      polymerOverlapPartition n l (G g) / R g ^ 2 ≤ Q * Real.sqrt (polymerLength n : ℝ)}
  have hg : MeasurableSet A ∧
      ENNReal.ofReal c ≤
        ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (polymerIndices n).card)) A ∧
      ∀ g ∈ A, ‖gradient (fun x => Real.log (R x)) g‖ ≤ D :=
    hgood n τ β hτ hτT hβ e
  obtain ⟨hAm, hAc, hAD⟩ := hg
  set v := bridgeVec n e with hvdef
  have hR : R = fun g => 𝔼 b ∈ walkBridges (polymerLength n),
      Real.exp (l * inner ℝ (v b) g - (polymerLength n : ℝ) * l ^ 2 / 2) := by
    funext g
    refine Finset.expect_congr rfl fun b _ => ?_
    rw [hvdef, inner_bridgeVec]
    rfl
  have hs : (walkBridges (polymerLength n)).Nonempty :=
    walkBridges_nonempty (even_polymerLength n)
  obtain ⟨hpos, hsmooth, hconv, -⟩ :=
    GaussianAnalysis.logSumExp_pos_contDiff_convexOn_norm_gradient_sq
      (walkBridges (polymerLength n)) hs v l ((polymerLength n : ℝ) * l ^ 2 / 2)
  have hRpos : ∀ g, 0 < R g := by
    intro g; rw [hR]; exact hpos g
  have hRdiff : Differentiable ℝ (fun g => Real.log (R g)) := by
    rw [hR]
    exact (hsmooth.differentiable (by simp)).log fun g => (hpos g).ne'
  have hRconv : ConvexOn ℝ Set.univ (fun g => Real.log (R g)) := by
    rw [hR]; exact hconv
  have hAne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hAc
    exact absurd hc.1 (not_lt.mpr hAc)
  have hlow : ∀ g, 1 / 2 * Real.exp (-D * Metric.infDist g A) ≤ R g :=
    GaussianAnalysis.mul_exp_neg_mul_infDist_le R hRpos hRdiff hRconv A (1 / 2) D hAne
      (fun a ha => ⟨ha.1, hAD a ha⟩)
  obtain ⟨-, hXlaw⟩ := hasLaw_polymerCellLp Ω P W hW n τ hτ e
  set X : Ω → EuclideanSpace ℝ (Fin (polymerIndices n).card) := fun ω =>
    WithLp.toLp 2 (fun m => W (polymerCellLp n τ (e m).val) ω) with hX
  have hRX : ∀ ω, polymerPartition n (polymerCoupling n τ β)
      (fun j => W (polymerCellLp n τ j) ω) = R (X ω) := by
    intro ω
    simp only [R, polymerPartition]
    refine Finset.expect_congr rfl fun b hb => ?_
    have hsum : ∑ i ∈ Finset.Icc 1 (polymerLength n),
        W (polymerCellLp n τ (i, walkPosition b i)) ω
        = ∑ i ∈ Finset.Icc 1 (polymerLength n), G (X ω) (i, walkPosition b i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
      have hmem := mem_polymerIndices_of_mem_walkBridges hb hi1 hiN
      simp only [G, hmem, ↓reduceDIte, hX, Equiv.apply_symm_apply]
    simp only [polymerExponentialWeight, l]
    rw [hsum]
  have hsub : {ω | polymerPartition n (polymerCoupling n τ β)
      (fun j => W (polymerCellLp n τ j) ω) < 1 / 2 * Real.exp (-D * r) * Real.exp (-D * z)} ⊆
      {ω | z + r < Metric.infDist (X ω) A} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hRX ω] at hω
    have h1 := hlow (X ω)
    by_contra hcon
    push Not at hcon
    have h2 : Real.exp (-D * (z + r)) ≤ Real.exp (-D * Metric.infDist (X ω) A) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h3 : 1 / 2 * Real.exp (-D * r) * Real.exp (-D * z) =
        1 / 2 * Real.exp (-D * (z + r)) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    linarith
  have hmass : c ≤ P.real {ω | X ω ∈ A} := by
    rw [hXlaw.measureReal_eq (p := fun x => x ∈ A) hAm]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hAc
  have hG : ProbabilityTheory.HasLaw (fun ω => X ω - 0)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (polymerIndices n).card))) P := by
    simpa only [sub_zero] using hXlaw
  calc P {ω | polymerPartition n (polymerCoupling n τ β)
        (fun j => W (polymerCellLp n τ j) ω) < 1 / 2 * Real.exp (-D * r) * Real.exp (-D * z)}
      ≤ P {ω | z + r < Metric.infDist (X ω) A} := measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (-(z ^ 2) / 2)) :=
      GaussianAnalysis.gaussian_infDist_gt_le_of_hasLaw P X 0 hG A c z hc.1 hmass hz

end GreensCDRP

end
