module

public import GreensCDRP.KarlinMcGregor.PositiveGridMassAux
import GreensCDRP.Polymer.Provider.P2PFiniteDimRNBounds

/-! Positive compact-endpoint grid mass in `prop:KMG`. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- The grid step of `prop:KMG` gives uniformly positive mass to every bounded
Borel product of positive volume, uniformly over compact endpoint boxes. -/
theorem p2p_grid_mass_uniform_pos
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s t β K : ℝ) (h : s < t), 0 < K →
      ∀ (k : ℕ) (τ : Fin k → ↥(Ioo s t)), StrictMono τ →
      ∀ B : Fin k → Set ℝ,
        (∀ i, MeasurableSet (B i) ∧ B i ⊆ Icc (-K) K ∧ 0 < volume (B i)) →
        ∃ c : ℝ≥0∞, 0 < c ∧ ∀ (x : ℝ), x ∈ Icc (-K) K →
          ∀ (y : ℝ), y ∈ Icc (-K) K →
          ∀ Q : PathLaw s t, IsP2PPolymer (Z ω) β s y t x h Q →
          c ≤ Q.toMeasure {X | ∀ i, X ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩ ∈ B i} := by
  classical
  -- Choose the simultaneous RN event before any grid or endpoints.
  filter_upwards [p2pFiniteDim_rnDeriv_bounds_ae_provider Ω P W hW Z hZ] with ω hω
  intro s t β K h hK k τ hτ B hB
  let T := |s| + |t| + 2
  let Bβ := |β| + 2
  have hT : 1 < T := by dsimp [T]; linarith only [abs_nonneg s, abs_nonneg t]
  have hBβ : 1 < Bβ := by dsimp [Bβ]; linarith only [abs_nonneg β]
  have hsT : s ∈ Icc (-T) T := by
    constructor <;> dsimp [T] <;> linarith only [le_abs_self s, neg_abs_le s, abs_nonneg t]
  have htT : t ∈ Icc (-T) T := by
    constructor <;> dsimp [T] <;> linarith only [le_abs_self t, neg_abs_le t, abs_nonneg s]
  have hβ : β ∈ Icc (-Bβ) Bβ := by
    constructor <;> dsimp [Bβ] <;> linarith only [le_abs_self β, neg_abs_le β]
  obtain ⟨C, hC, hRN⟩ := hω T Bβ hT hBβ k
  -- Pad the strictly interior observations by the two outer times.
  let u : Fin k → ↥(Icc s t) := fun i => ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩
  let l : ↥(Icc s t) := ⟨s, le_rfl, h.le⟩
  let r : ↥(Icc s t) := ⟨t, h.le, le_rfl⟩
  let σ : Fin (k + 2) → ↥(Icc s t) := Fin.cons l (Fin.snoc u r)
  have hσ : StrictMono σ := by
    apply Fin.strictMono_cons.mpr
    constructor
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Fin.snoc_last] using (show l < r from h)
      · simpa only [Fin.snoc_castSucc] using (show l < u i from (τ i).2.1)
    · intro i j
      refine Fin.lastCases ?_ (fun b => ?_) j
      · refine Fin.lastCases ?_ (fun a => ?_) i
        · intro hij; exact False.elim (lt_irrefl _ hij)
        · intro _
          simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
            (show u a < r from (τ a).2.2)
      · refine Fin.lastCases ?_ (fun a => ?_) i
        · intro hij; exact False.elim (not_lt_of_ge (Fin.le_last _) hij)
        · intro hij
          simpa only [Fin.snoc_castSucc] using
            (show u a < u b from hτ (Fin.castSucc_lt_castSucc_iff.mp hij))
  have hσ0 : (σ 0).1 = s := rfl
  have hσlast : (σ (Fin.last (k + 1))).1 = t := by simp only [σ, Fin.cons_last, Fin.snoc_last, r]
  let v : Fin (k + 2) → ℝ := fun i => (σ i).1
  have hv : StrictMono v := (Subtype.strictMono_coe _).comp hσ
  -- The heat density is bounded below on the full compact coordinate box.
  obtain ⟨d, hd, hheat⟩ := heat_grid_density_uniform_pos v hv K
  let M := (1 + K ^ (4 : ℝ) + K ^ (4 : ℝ)) ^ (k + 1)
  have hM : 0 < M := by
    apply pow_pos
    have hK4 := Real.rpow_nonneg hK.le (4 : ℝ)
    linarith only [hK4]
  let a := C⁻¹ * M⁻¹
  have ha : 0 < a := mul_pos (inv_pos.mpr hC) (inv_pos.mpr hM)
  let A := Set.pi Set.univ B
  have hA : MeasurableSet A := MeasurableSet.pi Set.countable_univ (fun i _ => (hB i).1)
  have hvol : 0 < (volume : Measure (Fin k → ℝ)) A := by
    rw [volume_pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => ne_of_gt (hB i).2.2))
  refine ⟨ENNReal.ofReal a * (ENNReal.ofReal d * volume A),
    ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr ha))
      (ne_of_gt (ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr hd)) (ne_of_gt hvol))), ?_⟩
  intro x hx y hy Q hQ
  have hpad (w : Fin k → ℝ) (hw : w ∈ A) :
      ∀ i, (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i ∈ Icc (-K) K := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hy
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [Fin.cons_succ, Fin.snoc_last] using hx
      · simpa only [Fin.cons_succ, Fin.snoc_castSucc] using
          (hB j).2.1 (hw j (Set.mem_univ j))
  obtain ⟨hden, hstep, _, hrn⟩ :=
    hRN v hv (by simpa only [v, hσ0] using hsT)
      (by simpa only [v, hσlast] using htT) y x β hβ
  let R := p2pFiniteDimLaw (Z ω) β y x v hv hden hstep
  let BB := p2pFiniteDimLaw 1 0 y x v hv (by simp) (by intro w i; simp)
  -- Integrate the positive heat density over the arbitrary Borel product.
  have hBB : ENNReal.ofReal d * volume A ≤ BB A := by
    unfold BB p2pFiniteDimLaw
    rw [withDensity_apply _ hA, ← setLIntegral_const]
    apply setLIntegral_mono' hA
    intro w hw
    apply ENNReal.ofReal_le_ofReal
    simpa only [ContinuousMap.one_apply, mul_one, Fin.cons_zero, Fin.cons_last,
      Fin.snoc_last] using hheat (Fin.cons y (Fin.snoc w x)) (hpad w hw)
  -- Bound the quartic weight and then integrate the RN lower estimate.
  have hrnA : ∀ᵐ w ∂BB, w ∈ A → a ≤ (R.rnDeriv BB w).toReal := by
    filter_upwards [hrn] with w hw hwA
    have hwpos : 0 < ∏ i : Fin (k + 1),
        (1 + |(Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i.succ| ^ (4 : ℝ) +
          |(Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i.castSucc| ^ (4 : ℝ)) :=
      Finset.prod_pos (fun i _ => by positivity)
    have hwle := grid_quartic_weight_le K (Fin.cons y (Fin.snoc w x)) (hpad w hwA)
    exact (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hM hwpos).mpr hwle)
      (inv_nonneg.mpr hC.le)).trans hw.2.2.2.1
  have hmass : ENNReal.ofReal a * (ENNReal.ofReal d * volume A) ≤ R A :=
    (mul_le_mul_right hBB _).trans (grid_mass_ge_of_rnDeriv R BB A hA a hrnA)
  -- Identify this padded interior marginal with the characterized path law.
  obtain ⟨hdenQ, hstepQ, heq⟩ := hQ k σ hσ hσ0 hσlast
  have hm : Measurable (fun X : Path s t => fun i : Fin k => X (u i)) :=
    measurable_pi_iff.mpr (fun i => ContinuousMap.measurable_eval (u i))
  have hmap : Q.toMeasure.map (fun X => fun i : Fin k => X (u i)) = R := by
    simpa only [σ, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc] using heq
  have hevent : (fun X : Path s t => fun i : Fin k => X (u i)) ⁻¹' A =
      {X : Path s t | ∀ i, X (u i) ∈ B i} := by
    ext X
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq, A]
  rw [← hmap, Measure.map_apply hm hA, hevent] at hmass
  exact hmass

end GreensCDRP

end
