module

public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Polymer.Provider.P2PMarkovAux
public import PathLaws.Brownian.Provider.CenteredBridgeLaw
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Measurability and conditional multiplication for the cells in `prop:KMG`. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal

/-- The centered oscillation event on one cell of the partition in `prop:KMG`. -/
def centeredCellEvent {a b : ℝ} (h : a < b) (ε : ℝ) : Set (Path a b) :=
  {X | ∀ p q : ↥(Icc a b), |(centeredPath h X) p - (centeredPath h X) q| < ε}

/-- The cell event in `prop:KMG` is Borel: on the compact square of times,
the continuous absolute increment attains its supremum. -/
theorem measurableSet_centeredCellEvent {a b : ℝ} (h : a < b) (ε : ℝ) :
    MeasurableSet (centeredCellEvent h ε) := by
  let : Nonempty ↥(Icc a b) := ⟨⟨a, le_rfl, h.le⟩⟩
  let f : Path a b → (↥(Icc a b) × ↥(Icc a b)) → ℝ :=
    fun X p => |X p.1 - X p.2|
  have hf : Continuous (Function.uncurry f) := by
    dsimp only [f, Function.uncurry]
    fun_prop
  have hc : Continuous (fun X => sSup (f X '' univ)) :=
    isCompact_univ.continuous_sSup hf
  have heq : {X : Path a b | ∀ p q, |X p - X q| < ε} =
      {X | sSup (f X '' univ) < ε} := by
    ext X
    rw [mem_ofPred_eq, mem_ofPred_eq,
      isCompact_univ.sSup_lt_iff_of_continuous Set.univ_nonempty
        (show Continuous (f X) from hf.comp (continuous_const.prodMk continuous_id)).continuousOn]
    simp only [mem_univ, forall_const, Prod.forall, f]
  change MeasurableSet ((centeredPath h) ⁻¹' {X : Path a b | ∀ p q, |X p - X q| < ε})
  rw [heq]
  exact (measurableSet_lt hc.measurable measurable_const).preimage (measurable_centeredPath h)

/-- Restricting to a subinterval visible in a coordinate σ-algebra is measurable,
as needed when retaining the other cells in `prop:KMG`. -/
theorem measurable_restrictPath_of_coordinates {s a b t : ℝ}
    (hsa : s ≤ a) (hbt : b ≤ t) (m : MeasurableSpace (Path s t))
    (heval : ∀ r : ↥(Icc a b),
      @Measurable _ _ m inferInstance (fun X : Path s t =>
        X ⟨r.1, hsa.trans r.2.1, r.2.2.trans hbt⟩)) :
    @Measurable _ _ m inferInstance (restrictPath hsa hbt) :=
  ContinuousMap.measurable_iff_eval.mpr heval

/-- In the grid event of `prop:KMG`, replace any outer endpoint coordinates
by their prescribed pinned values. -/
noncomputable def pinnedPathGrid {s t : ℝ} {n : ℕ} (τ : Fin n → ↥(Icc s t))
    (y x : ℝ) (X : Path s t) : Fin n → ℝ :=
  fun j => if (τ j).1 = s then y else if (τ j).1 = t then x else X (τ j)

/-- The pinned version of the grid in `prop:KMG` agrees with the original
grid on every path with the prescribed endpoint values. -/
theorem pinnedPathGrid_eq {s t : ℝ} {n : ℕ} (h : s < t)
    (τ : Fin n → ↥(Icc s t)) (y x : ℝ) (X : Path s t)
    (hy : X ⟨s, le_rfl, h.le⟩ = y) (hx : X ⟨t, h.le, le_rfl⟩ = x) :
    pinnedPathGrid τ y x X = pathGrid τ X := by
  funext j
  dsimp only [pinnedPathGrid, pathGrid]
  split_ifs with hs ht
  · exact hy.symm.trans (congrArg X (Subtype.ext hs.symm))
  · exact hx.symm.trans (congrArg X (Subtype.ext ht.symm))
  · rfl

/-- The pinned grid and every other cell are outside tests for a chosen cell
in `prop:KMG`. At a boundary cell only the other side is needed. -/
theorem measurableSet_grid_other_cells {s t ε : ℝ} {n : ℕ}
    (τ : Fin (n + 1) → ↥(Icc s t)) (hτ : StrictMono τ) (i : Fin n)
    (y x : ℝ) (m : MeasurableSpace (Path s t))
    (heval : ∀ r : ↥(Icc s t),
      (r ≤ τ i.castSucc ∧ s < (τ i.castSucc).1) ∨
      (τ i.succ ≤ r ∧ (τ i.succ).1 < t) →
      @Measurable _ _ m inferInstance (fun X : Path s t => X r))
    (A : Set (Fin (n + 1) → ℝ)) (hA : MeasurableSet A)
    (S : Finset (Fin n)) (hi : i ∉ S) :
    @MeasurableSet _ m {X : Path s t | pinnedPathGrid τ y x X ∈ A ∧
      ∀ j ∈ S, restrictPath (τ j.castSucc).2.1 (τ j.succ).2.2 X ∈
        centeredCellEvent (show (τ j.castSucc).1 < (τ j.succ).1 from
          hτ (Fin.castSucc_lt_succ (i := j))) ε} := by
  classical
  have hgrid : @Measurable _ _ m inferInstance (pinnedPathGrid τ y x) := by
    apply Measurable.of_eval
    intro j
    dsimp only [pinnedPathGrid]
    split_ifs with hs ht
    · exact measurable_const
    · exact measurable_const
    · apply heval
      by_cases hj : j ≤ i.castSucc
      · have hj' : (τ j).1 ≤ (τ i.castSucc).1 := hτ.monotone hj
        exact Or.inl ⟨hj', (lt_of_le_of_ne (τ j).2.1 (Ne.symm hs)).trans_le hj'⟩
      · have hij : i.succ ≤ j := by
          change i.val + 1 ≤ j.val
          have hj' : ¬ j.val ≤ i.val := hj
          omega
        have hij' : (τ i.succ).1 ≤ (τ j).1 := hτ.monotone hij
        exact Or.inr ⟨hij', hij'.trans_lt (lt_of_le_of_ne (τ j).2.2 ht)⟩
  apply (hA.preimage hgrid).inter
  apply Measurable.setOf
  apply Measurable.forall
  intro j
  apply Measurable.forall
  intro hj
  apply measurableSet_setOfPred.mp
  apply (measurableSet_centeredCellEvent (hτ (Fin.castSucc_lt_succ (i := j))) ε).preimage
  apply measurable_restrictPath_of_coordinates
  intro r
  apply heval
  have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
  rcases lt_or_gt_of_ne hji with hji | hij
  · have hle : (τ j.succ).1 ≤ (τ i.castSucc).1 := hτ.monotone (by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      exact hji)
    exact Or.inl ⟨r.2.2.trans hle,
      ((τ j.castSucc).2.1.trans_lt (hτ (Fin.castSucc_lt_succ (i := j)))).trans_le hle⟩
  · have hle : (τ i.succ).1 ≤ (τ j.castSucc).1 := hτ.monotone (by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      exact hij)
    exact Or.inr ⟨hle.trans r.2.1,
      (hle.trans_lt (hτ (Fin.castSucc_lt_succ (i := j)))).trans_le (τ j.succ).2.2⟩

/-- A conditional cell probability at least one half multiplies the retained
outside event by one half in `prop:KMG`. -/
theorem half_mul_measure_le_inter_of_condExp {α : Type*} [mα : MeasurableSpace α]
    (Q : ProbabilityMeasure α) (m : MeasurableSpace α) (hm : m ≤ mα)
    : letI : MeasurableSpace α := mα
    ∀ (E G : Set α), MeasurableSet[m] E → MeasurableSet G →
    ∀ p : α → ℝ,
    (condExp m Q.toMeasure (G.indicator (fun _ => (1 : ℝ))) =ᵐ[Q.toMeasure] p) →
    (∀ᵐ X ∂Q.toMeasure, X ∈ E → (1 / 2 : ℝ) ≤ p X) →
    (1 / 2 : ℝ≥0∞) * Q.toMeasure E ≤ Q.toMeasure (E ∩ G) := by
  let : MeasurableSpace α := mα
  intro E G hE hG p hcond hlower
  have hi : Integrable (G.indicator (fun _ => (1 : ℝ))) Q.toMeasure :=
    (integrable_const 1).indicator hG
  have hp : Integrable p Q.toMeasure := integrable_condExp.congr hcond
  have hreal : (1 / 2 : ℝ) * (Q.toMeasure E).toReal ≤
      (Q.toMeasure (E ∩ G)).toReal := by
    calc
      _ = ∫ _ in E, (1 / 2 : ℝ) ∂Q.toMeasure := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
        rfl
      _ ≤ ∫ X in E, p X ∂Q.toMeasure :=
        setIntegral_mono_on_ae (integrable_const _).integrableOn hp.integrableOn
          (hm _ hE) hlower
      _ = ∫ X in E, condExp m Q.toMeasure (G.indicator (fun _ => (1 : ℝ))) X
          ∂Q.toMeasure := integral_congr_ae (ae_restrict_of_ae hcond.symm)
      _ = ∫ X in E, G.indicator (fun _ => (1 : ℝ)) X ∂Q.toMeasure :=
        setIntegral_condExp hm hi hE
      _ = _ := by rw [setIntegral_indicator hG, setIntegral_const, smul_eq_mul, mul_one]; rfl
  apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat] using hreal

/-- The indicator of a cell in `prop:KMG` is integrable, and its probability
lower bound is the lower bound for its real expectation. -/
theorem half_le_pathExpectation_indicator {a b : ℝ} (Q : PathLaw a b)
    (G : Set (Path a b)) (hG : MeasurableSet G)
    (hhalf : (1 / 2 : ℝ≥0∞) ≤ Q.toMeasure G) :
    Integrable (G.indicator (fun _ => (1 : ℝ))) Q.toMeasure ∧
      (1 / 2 : ℝ) ≤ pathExpectation Q (G.indicator (fun _ => (1 : ℝ))) := by
  refine ⟨(integrable_const 1).indicator hG, ?_⟩
  change (1 / 2 : ℝ) ≤ ∫ X, G.indicator (1 : Path a b → ℝ) X ∂Q.toMeasure
  rw [integral_indicator_one hG]
  have hh := (ENNReal.toReal_le_toReal (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞)
    (measure_ne_top Q.toMeasure G)).mpr hhalf
  simpa only [measureReal_def, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using hh

/-- Every coordinate on either closed outside interval is measurable for
the outside σ-algebra in `prop:polyexist(iii)`, used in `prop:KMG`. -/
theorem measurable_outsidePathSigma_eval {s a b t : ℝ}
    (hsa : s < a) (hab : a < b) (hbt : b < t)
    (r : ↥(Icc s t)) (hr : r.1 ≤ a ∨ b ≤ r.1) :
    @Measurable _ _ (outsidePathSigma hsa hab hbt) inferInstance
      (fun X : Path s t => X r) := by
  rcases hr with hr | hr
  · let q : ↥(Icc s a) := ⟨r.1, r.2.1, hr⟩
    apply Measurable.of_comap_le
    exact (le_iSup (fun q : ↥(Icc s a) => (borel ℝ).comap
      (fun X : Path s t => X ⟨q.1, q.2.1, q.2.2.trans (hab.trans hbt).le⟩)) q).trans le_sup_left
  · let q : ↥(Icc b t) := ⟨r.1, hr, r.2.2⟩
    apply Measurable.of_comap_le
    exact (le_iSup (fun q : ↥(Icc b t) => (borel ℝ).comap
      (fun X : Path s t => X ⟨q.1, (hsa.trans hab).le.trans q.2.1, q.2.2⟩)) q).trans le_sup_right

/-- Repeating the conditional cell estimate gives the product bound in
`prop:KMG`, with the grid event retained at every step. -/
theorem pow_half_mul_measure_le_cells {α : Type*} [MeasurableSpace α]
    (Q : ProbabilityMeasure α) {n : ℕ} (E : Set α) (C : Fin n → Set α)
    (hstep : ∀ (i : Fin n) (S : Finset (Fin n)), i ∉ S →
      (1 / 2 : ℝ≥0∞) * Q.toMeasure {X | X ∈ E ∧ ∀ j ∈ S, X ∈ C j} ≤
        Q.toMeasure ({X | X ∈ E ∧ ∀ j ∈ S, X ∈ C j} ∩ C i)) :
    (1 / 2 : ℝ≥0∞) ^ n * Q.toMeasure E ≤
      Q.toMeasure (E ∩ {X | ∀ i, X ∈ C i}) := by
  classical
  have hprod (S : Finset (Fin n)) :
      (1 / 2 : ℝ≥0∞) ^ S.card * Q.toMeasure E ≤
        Q.toMeasure {X | X ∈ E ∧ ∀ j ∈ S, X ∈ C j} := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.card_empty, pow_zero, one_mul,
        Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]; exact le_rfl
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ, mul_right_comm, mul_comm _ (1 / 2)]
      have heq : ({X | X ∈ E ∧ ∀ j ∈ S, X ∈ C j} ∩ C i) =
          {X | X ∈ E ∧ ∀ j ∈ insert i S, X ∈ C j} := by
        ext X
        simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_insert,
          forall_eq_or_imp, and_left_comm, and_comm]
      exact (mul_le_mul_right ih (1 / 2)).trans ((hstep i S hi).trans_eq (congrArg Q.toMeasure heq))
  change (1 / 2 : ℝ≥0∞) ^ n * Q.toMeasure E ≤
    Q.toMeasure {X | X ∈ E ∧ ∀ i, X ∈ C i}
  simpa only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, forall_const]
    using hprod Finset.univ

/-- A mixture with two Dirac boundaries is its single pinned P2P law, by
`eq:m2mdef`, as used at the boundary cells in `prop:KMG`. -/
theorem eq_p2p_of_isM2MPolymer_dirac {z : NormalizedGreenFunction}
    {β s t x y : ℝ} {h : s < t} {R : ℝ → ℝ → PathLaw s t} {M : PathLaw s t}
    (hM : IsM2MPolymer z β s t h (Measure.dirac y) (Measure.dirac x) R M) :
    M = R y x := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro A hA
  have hpart : measureToMeasurePartitionFunction z β s t h (Measure.dirac y) (Measure.dirac x) =
      ENNReal.ofReal (heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β)) := by
    simp only [measureToMeasurePartitionFunction, superposition, lintegral_dirac]
  rw [(hM.2.2.2.2 A hA).2, lintegral_dirac, lintegral_dirac, ← hpart,
    ← mul_assoc, ENNReal.inv_mul_cancel hM.2.2.1.ne' hM.2.2.2.1.ne, one_mul]

end GreensCDRP

end
